import Verif.VerifiedLcnfImpure.Test.Serialize
import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import Verif.VerifiedLcnfImpure.Test.ExpectedDiffs
import Verif.VerifiedLcnfImpure.Passes.PushProj
import Verif.VerifiedLcnfImpure.Passes.ResetReuse
import Verif.VerifiedLcnfImpure.Passes.ElimDead
import Verif.VerifiedLcnfImpure.Passes.SimpCase
import Verif.VerifiedLcnfImpure.Passes.InferBorrow

/-!
Checks on the outputs of `explicitRc` recorded by `Test/Dump.lean` that every `reuse` initializes
all `usize` slots and all scalar bytes of its constructor: the `uset`/`sset` instructions on the
result that follow the `reuse`, possibly after `reset`s of other variables, must cover the slots
`[0, info.usize)` and the bytes `[0, info.ssize)`. The same is counted for `ctor`, for comparison.

It also checks `Decl.RefDiscrsUnstored` on the output of `toImpure` (the input of `pushProj`
occurrence 0), and `Decl.CtorsCovered` and `Decl.ReuseCovered` (with `Sem.Code.setsAfter`, so no
`reset` may come between) on the output of `toImpure` and on the outputs of the passes up to
`inferBorrow`, and `Decl.CasesImpureTypesKnown` on the same stages. For the declarations of the
invocations listed in `Test/ExpectedDiffs.lean`, it checks the outputs of the translated passes
instead of the recorded ones. Not verified.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/CoverCheck.lean <dump.json>`
-/

open Lean Compiler LCNF Ser ImpureType

namespace VerifCoverCheck

def scalarBytes? (ty : Expr) : Option Nat :=
  if ty == uint8 then some 1
  else if ty == uint16 then some 2
  else if ty == uint32 then some 4
  else if ty == uint64 then some 8
  else if ty == usize then some (System.Platform.numBits / 8)
  else if ty == float then some 8
  else if ty == float32 then some 4
  else none

/-- The slots and bytes of `info` that the sets following `let r := _` leave uninitialized. -/
def uncovered (r : FVarId) (info : CtorInfo) (k : Code .impure) : List Nat × List Nat := Id.run do
  let mut slots : Array Bool := Array.replicate info.usize false
  let mut bytes : Array Bool := Array.replicate info.ssize false
  let mut k := k
  repeat
    match k with
    | .uset x i _ k' _ =>
      if x != r then break
      if info.size ≤ i then slots := slots.setIfInBounds (i - info.size) true
      k := k'
    | .sset x _ off _ ty k' _ =>
      if x != r then break
      for b in [off:off + (scalarBytes? ty).getD 0] do
        bytes := bytes.setIfInBounds b true
      k := k'
    | .oset x _ _ k' _ =>
      if x != r then break
      k := k'
    | .let d k' =>
      unless d.value matches .reset .. do break
      k := k'
    | _ => break
  let missing (a : Array Bool) := (List.range a.size).filter (!a[·]!)
  return (missing slots, missing bytes)

/-- Whether two of the sets directly following `let r := _` write the same slot or byte. -/
def overlapping (r : FVarId) (k : Code .impure) : Bool := Id.run do
  let mut slots : Array Nat := #[]
  let mut ranges : Array (Nat × Nat) := #[]
  let mut k := k
  repeat
    match k with
    | .oset x i _ k' _ | .uset x i _ k' _ =>
      if x != r then break
      slots := slots.push i
      k := k'
    | .sset x _ off _ ty k' _ =>
      if x != r then break
      ranges := ranges.push (off, (scalarBytes? ty).getD 0)
      k := k'
    | _ => break
  let dupSlot := slots.toList.any fun i => slots.toList.count i > 1
  let rs := ranges.toList
  let dupByte := (List.range rs.length).any fun a => (List.range rs.length).any fun b =>
    a < b && !(rs[a]!.1 + rs[a]!.2 ≤ rs[b]!.1 || rs[b]!.1 + rs[b]!.2 ≤ rs[a]!.1)
  return dupSlot || dupByte

structure Stats where
  reuses : Nat := 0
  reusesUncovered : Nat := 0
  reusesOverlapping : Nat := 0
  ctors : Nat := 0
  ctorsUncovered : Nat := 0
  examples : Array String := #[]

partial def visit (decl : Name) (s : Stats) : Code .impure → Stats
  | .let d k =>
    let s := match d.value with
      | .reuse .. =>
        if overlapping d.fvarId k then
          let msg := s!"{decl}: reuse into {d.binderName}: overlapping sets"
          { s with reusesOverlapping := s.reusesOverlapping + 1, examples := s.examples.push msg }
        else s
      | _ => s
    let s := match d.value with
      | .reuse _ info _ _ | .ctor info _ =>
        if info.usize = 0 ∧ info.ssize = 0 then s
        else
          let isReuse := d.value matches .reuse ..
          let (ms, mb) := uncovered d.fvarId info k
          let bad := !ms.isEmpty || !mb.isEmpty
          let s := if isReuse then
              { s with reuses := s.reuses + 1, reusesUncovered := s.reusesUncovered + if bad then 1 else 0 }
            else
              { s with ctors := s.ctors + 1, ctorsUncovered := s.ctorsUncovered + if bad then 1 else 0 }
          if bad then
            let kind := if isReuse then "reuse" else "ctor"
            let msg := s!"{decl}: {kind} {info.name} into {d.binderName}: uninitialized usize slots {ms}, scalar bytes {mb}"
            { s with examples := s.examples.push msg }
          else s
      | _ => s
    visit decl s k
  | .jp d k => visit decl (visit decl s d.value) k
  | .cases c => c.alts.foldl (fun s a => visit decl s a.getCode) s
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => visit decl s k
  | _ => s

/-- `Sem.ObjSetsCover r info k`. -/
def setsCover (r : FVarId) (info : CtorInfo) (k : Code .impure) : Bool :=
  let (slots, ranges) := Sem.Code.setsAfter r k
  slots.Nodup && (List.range info.usize).all (fun s => slots.contains (info.size + s)) &&
    ranges.Pairwise (fun b₁ b₂ => b₁.1 + b₁.2 ≤ b₂.1 ∨ b₂.1 + b₂.2 ≤ b₁.1) &&
    (List.range info.ssize).all fun b => ranges.any fun o => o.1 ≤ b && b < o.1 + o.2

/-- `Sem.KnownImpureTy`. -/
def knownImpureTy (ty : Expr) : Bool :=
  ty == object || ty == tobject || ty == ImpureType.tagged || ty == void || ty == erased ||
    (scalarBytes? ty).isSome

structure ExactStats where
  cases : Nat := 0
  casesBad : Nat := 0
  stores : Nat := 0
  storesBad : Nat := 0
  ctors : Nat := 0
  ctorsScalar : Nat := 0
  ctorsBad : Nat := 0
  reuses : Nat := 0
  reusesScalar : Nat := 0
  reusesBad : Nat := 0
  examples : Array String := #[]

/--
Counts the `ctor`s and `reuse`s of `c` and those that violate `Code.CtorsCovered` or
`Code.ReuseCovered`, and the `cases` of `c` and those that violate `Code.CasesImpureTypesKnown`.
-/
partial def visitExact (stage : String) (decl : Name) (s : ExactStats) : Code .impure → ExactStats
  | .let d k =>
    let s := match d.value with
      | .ctor info _ _ =>
        let bad := !setsCover d.fvarId info k
        { s with ctors := s.ctors + 1,
                 ctorsScalar := s.ctorsScalar + if info.usize = 0 ∧ info.ssize = 0 then 0 else 1,
                 ctorsBad := s.ctorsBad + if bad then 1 else 0,
                 examples := if bad then s.examples.push s!"{stage}: {decl}: ctor {info.name} into {d.binderName}" else s.examples }
      | .reuse _ info _ _ _ =>
        let bad := !setsCover d.fvarId info k
        { s with reuses := s.reuses + 1,
                 reusesScalar := s.reusesScalar + if info.usize = 0 ∧ info.ssize = 0 then 0 else 1,
                 reusesBad := s.reusesBad + if bad then 1 else 0,
                 examples := if bad then s.examples.push s!"{stage}: {decl}: reuse {info.name} into {d.binderName}" else s.examples }
      | _ => s
    visitExact stage decl s k
  | .jp d k => visitExact stage decl (visitExact stage decl s d.value) k
  | .cases c =>
    let bad := !knownImpureTy (mkConst c.typeName)
    let s := { s with cases := s.cases + 1, casesBad := s.casesBad + if bad then 1 else 0,
                      examples := if bad then s.examples.push s!"{stage}: {decl}: cases on {c.typeName}" else s.examples }
    c.alts.foldl (fun s a => visitExact stage decl s a.getCode) s
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => visitExact stage decl s k
  | _ => s

/-- The values of the `sset`s and `uset`s of `c`. -/
partial def stored : Code .impure → List FVarId
  | .let _ k | .oset _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _
  | .del _ k _ => stored k
  | .uset _ _ z k _ | .sset _ _ _ z _ k _ => z :: stored k
  | .jp d k => stored d.value ++ stored k
  | .cases c => c.alts.toList.flatMap (stored ·.getCode)
  | _ => []

/-- The discriminants of the `cases` of `c` with an alternative of a constructor with fields. -/
partial def refDiscrs : Code .impure → List FVarId
  | .let _ k | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => refDiscrs k
  | .jp d k => refDiscrs d.value ++ refDiscrs k
  | .cases c =>
    let here := if c.alts.any (fun | .ctorAlt info _ => info.isRef | _ => false) then [c.discr] else []
    here ++ c.alts.toList.flatMap (refDiscrs ·.getCode)
  | _ => []

/-- Adds the coverage counts of `c` to `e`, and on the output of `toImpure` the stores of discriminants. -/
def checkDecl (stage : String) (decl : Name) (e : ExactStats) (c : Code .impure)
    (translated := false) : ExactStats := Id.run do
  let what := if translated then s!"{stage} (translated)" else stage
  let mut e := visitExact what decl e c
  if stage == "toImpure" then
    let rs := refDiscrs c
    for y in stored c do
      e := { e with stores := e.stores + 1 }
      if rs.contains y then
        e := { e with storesBad := e.storesBad + 1,
                      examples := e.examples.push s!"{what}: {decl}: stores the discriminant {y.name}" }
  return e

/-- The recorded declarations of the pre-boxing stages: the output of `toImpure` and of each pass up to `inferBorrow`. -/
def exactStages (name : Name) (occurrence : Nat) : List (String × String) :=
  if name == `pushProj && occurrence == 0 then [("toImpure", "input"), ("pushProj", "output")]
  else if name == `resetReuse || name == `simpCase || name == `inferBorrow ||
      (name == `elimDeadVars && occurrence == 0) then [(name.toString, "output")]
  else []

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def mkLCtx (decls : Array (Decl .impure)) : LCtx :=
  let b := Binders.ofDecls decls
  let lctx := b.params.foldl (·.addParam ·) {}
  let lctx := b.letDecls.foldl (·.addLetDecl ·) lctx
  b.funDecls.foldl (·.addFunDecl ·) lctx

/--
Runs the translated passes up to `inferBorrow` on the recorded invocation `inv` of `pushProj`
occurrence 0, and returns the input and the output of each pass.
-/
def replay (env : Environment) (inv : Json) : IO (List (String × Array (Decl .impure))) := do
  let input ← liftDec <| decDecls (← liftDec <| field inv "input")
  let ngen ← liftDec <| decNameGenerator (← liftDec <| field inv "ngen")
  let nextIdx ← liftDec <| getNat (← liftDec <| field inv "nextIdx")
  let sigs ← liftDec <| (← liftDec <| getArr "sigs" (← liftDec <| field inv "sigs")).mapM decSignature
  let exports ← liftDec <| (← liftDec <| getArr "exports" (← liftDec <| field inv "exports")).mapM decName
  let env ← IO.ofExcept <| exports.foldlM (init := env) fun env n => exportAttr.setParam env n n
  let s : CompilerM.State := {
    lctx := mkLCtx input
    nextIdx
    ngen
    env
    impureSigs := sigs.foldl (fun m sig => m.insert sig.name sig) {}
  }
  let x : CompilerM (List (String × Array (Decl .impure))) := do
    let d₁ ← (pushProj (occurrence := 0)).run input
    let d₂ ← insertResetReuse.run d₁
    let d₃ ← (elimDeadVars (phase := .impure) (occurrence := 0)).run d₂
    let d₄ ← simpCase.run d₃
    let d₅ ← inferBorrow.run d₄
    return [("toImpure", input), ("pushProj", d₁), ("resetReuse", d₂), ("elimDeadVars", d₃),
      ("simpCase", d₄), ("inferBorrow", d₅)]
  match (x { phase := .impure, config := {} }).run s with
  | .error e => throw <| IO.userError s!"translated passes failed: {← e.toMessageData.toString}"
  | .ok (out, _) => return out

def touchesDiff (decls : Array (Decl .impure)) : Bool :=
  VerifExpectedDiffs.expectedDiffs.any fun d => decls.any (·.name == d.decl)

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: CoverCheck <dump.json>"; return 2
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let mut s : Stats := {}
  let stages := ["toImpure", "pushProj", "resetReuse", "elimDeadVars", "simpCase", "inferBorrow"]
  let mut exact : Std.HashMap String ExactStats := {}
  let mut skipped := 0
  let mut replayed := 0
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    let occurrence ← liftDec <| getNat (← liftDec <| field inv "occurrence")
    let stagesHere := exactStages name occurrence
    if !stagesHere.isEmpty && touchesDiff (← liftDec <| decDecls (← liftDec <| field inv "input")) then
      skipped := skipped + 1
      if name == `pushProj && occurrence == 0 then
        for (stage, decls) in ← replay (← mkEmptyEnvironment) inv do
          let mut e := exact.getD stage {}
          for decl in decls do
            if let .code c := decl.value then
              replayed := replayed + 1
              e := checkDecl stage decl.name e c (translated := true)
          exact := exact.insert stage e
      continue
    for (stage, fld) in stagesHere do
      let decls ← liftDec <| decDecls (← liftDec <| field inv fld)
      let mut e := exact.getD stage {}
      for decl in decls do
        if let .code c := decl.value then
          e := checkDecl stage decl.name e c
      exact := exact.insert stage e
    unless name == `explicitRc do continue
    let output ← liftDec <| decDecls (← liftDec <| field inv "output")
    for decl in output do
      if let .code c := decl.value then
        s := visit decl.name s c
  for e in s.examples do
    IO.eprintln s!"UNINITIALIZED {e}"
  IO.println s!"{s.reuses} reuses with scalar fields after explicitRc, {s.reusesUncovered} not fully initialized, {s.reusesOverlapping} reuses with overlapping sets; {s.ctors} ctors with scalar fields, {s.ctorsUncovered} not fully initialized"
  let mut exactBad := 0
  for stage in stages do
    let e := exact.getD stage {}
    for ex in e.examples do
      IO.eprintln s!"NOT COVERED {ex}"
    exactBad := exactBad + e.ctorsBad + e.reusesBad + e.storesBad + e.casesBad
    IO.println s!"CtorsCovered/ReuseCovered after {stage}: {e.ctors} ctors ({e.ctorsScalar} with scalar fields), {e.ctorsBad} not covered; {e.reuses} reuses ({e.reusesScalar} with scalar fields), {e.reusesBad} not covered"
    if stage == "toImpure" then
      IO.println s!"RefDiscrsUnstored after {stage}: {e.stores} usets/ssets, {e.storesBad} storing the discriminant of a cases with a constructor with fields"
    IO.println s!"CasesImpureTypesKnown after {stage}: {e.cases} cases, {e.casesBad} on a type name that is not a type of impure LCNF"
  IO.println s!"{skipped} invocations of expected differences replaced by the translated passes, {replayed} declarations of them checked"
  return if s.reusesUncovered == 0 && s.reusesOverlapping == 0 && exactBad == 0 then 0 else 1

end VerifCoverCheck

def main (args : List String) : IO UInt32 := VerifCoverCheck.main args
