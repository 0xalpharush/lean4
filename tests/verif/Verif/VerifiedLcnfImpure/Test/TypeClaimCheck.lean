import Verif.VerifiedLcnfImpure.Test.Serialize
import Lean.Runtime

/-!
Checks that the binder types of impure LCNF are compatible with the type claims of the typed Impure
level, and reports where they only refine a claim, or where `explicitBoxing` changes a binder type
other than by weakening it. Two types are compatible if some Impure-level value has both; the run fails
on incompatible types, unbound variables, and missing signatures or join points.

`τ ⊑ τ'` holds if every Impure-level value of type `τ` also has type `τ'`, with a scalar identified
with its boxed form and `void` treated like `tagged`. Claims involving `erased` always hold.

* (A) On the output of `toImpure` (the recorded input of `pushProj` occurrence 0) and on the input
  of `explicitBoxing`, the static type of every variable passed or returned must be `⊑` the type
  that the typed Impure level claims for it: call and partial application arguments against the
  parameter types of the callee, returned variables against the result type of the declaration,
  constructor and `reuse` arguments against `tobject` (the type `explicitBoxing` casts them to),
  jump arguments against the join point parameter types, and `cases` discriminants against the
  impure type `typeName` of the `cases`.
* (B) Every binder in both the input and the output of `explicitBoxing` has an input type `⊑` its
  output type.
* (C) On the input of `explicitBoxing`, every partial application of a function that does not need a
  boxed version (ignoring `@[extern]`, which only adds boxed versions) is of a function whose
  result type is not `erased` and which is not a borrowing array access, so that it has the
  calling convention of closures after boxing (`Sigs.BoxedConv`).
* (D) `Code.CasesTyOf`: in the inputs and outputs of all recorded invocations, from the output of
  `toImpure` on, every `cases` on a constructor has the same `typeName`.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/TypeClaimCheck.lean <dump.json>`
-/

open Lean Compiler LCNF Ser
open ImpureType (object tobject void erased uint8 uint16 uint32 uint64 usize float float32)

namespace VerifTypeClaimCheck

/-- The classes of Impure-level values that `Impure.Val.HasTy` distinguishes. -/
inductive VClass where
  | erased | u8 | u16 | u32 | u64 | usize | float | float32 | box | ptr
  deriving BEq, Inhabited

def classes : List VClass := [.erased, .u8, .u16, .u32, .u64, .usize, .float, .float32, .box, .ptr]

def VClass.isBox : VClass → Bool
  | .erased | .u8 | .u16 | .box => true
  | .u32 => System.Platform.numBits == 64
  | _ => false

def VClass.isPtr (c : VClass) : Bool :=
  match c with
  | .erased => false
  | _ => !c.isBox

def hasTy (ty : Expr) (c : VClass) : Bool :=
  if ty == object then c.isPtr
  else if ty == ImpureType.tagged || ty == void then c.isBox
  else if ty == tobject || ty == erased then true
  else if ty == uint8 then c == .u8
  else if ty == uint16 then c == .u16
  else if ty == uint32 then c == .u32
  else if ty == uint64 then c == .u64
  else if ty == usize then c == .usize
  else if ty == float then c == .float
  else if ty == float32 then c == .float32
  else false

def sub (τ τ' : Expr) : Bool :=
  τ == erased || τ' == erased || classes.all fun c => !hasTy τ c || hasTy τ' c

def compatible (τ τ' : Expr) : Bool :=
  τ == erased || τ' == erased || classes.any fun c => hasTy τ c && hasTy τ' c

/-- A variable with its static type and the construct that bound it. -/
structure VarInfo where
  ty : Expr
  kind : String
  origin : String

def litStr : LitValue → String
  | .nat n => s!"{n} : Nat"
  | .str s => s!"{repr s}"
  | .uint8 v => s!"{v} : UInt8"
  | .uint16 v => s!"{v} : UInt16"
  | .uint32 v => s!"{v} : UInt32"
  | .uint64 v => s!"{v} : UInt64"
  | .usize v => s!"{v} : USize"
  | .byteArray .. => "byte array"
  | .float v => s!"{v} : Float"
  | .float32 v => s!"{v} : Float32"

def originOf : LetValue .impure → String × String
  | .fap f #[] _ => ("constant", s!"constant {f}")
  | .fap f .. => ("call", s!"call of {f}")
  | .pap f .. => ("pap", s!"pap of {f}")
  | .fvar .. => ("closure application", "closure application")
  | .ctor info .. => ("ctor", s!"ctor {info.name}")
  | .oproj .. => ("oproj", "oproj")
  | .uproj .. => ("uproj", "uproj")
  | .sproj .. => ("sproj", "sproj")
  | .lit l .. => ("literal", s!"literal {litStr l}")
  | .erased => ("erased", "erased")
  | .reset .. => ("reset", "reset")
  | .reuse .. => ("reuse", "reuse")
  | .box .. => ("box", "box")
  | .unbox .. => ("unbox", "unbox")
  | _ => ("other", "other")

/-- The binders of `decl`. Variables are only unique within a declaration in the recorded output
of `toImpure`. -/
def varInfos (decl : Decl .impure) : Std.HashMap FVarId VarInfo :=
  let b := Binders.ofDecls #[decl]
  let m : Std.HashMap FVarId VarInfo := b.params.foldl (init := {}) fun m p =>
    m.insert p.fvarId { ty := p.type, kind := "parameter", origin := "parameter" }
  let m := b.funDecls.foldl (init := m) fun m d =>
    d.params.foldl (init := m) fun m p =>
      m.insert p.fvarId { ty := p.type, kind := "join point parameter", origin := "join point parameter" }
  b.letDecls.foldl (init := m) fun m d =>
    let (kind, origin) := originOf d.value
    m.insert d.fvarId { ty := d.type, kind, origin }

structure Failure where
  key : String
  sample : String
  fatal : Bool

structure State where
  failures : Array Failure := #[]
  /-- The number of `cases` discriminant claims checked, and how many of them the binder type equals. -/
  discrs : Nat := 0
  discrsExact : Nat := 0
  /-- The `typeName`s of the `cases` that match on each constructor, with a sample site. -/
  ctorTypes : Std.HashMap Name (Std.HashMap Name String) := {}
  /-- The number of `cases` checked for `Code.CasesTyOf`. -/
  casesTyOf : Nat := 0
  /-- The number of partial applications without boxed version checked for (C). -/
  paps : Nat := 0

abbrev M := StateT State IO

def report (key sample : String) (fatal := true) : M Unit :=
  modify fun s => { s with failures := s.failures.push { key, sample, fatal } }

def reportTypes (key : String) (τ τ' : Expr) (sample : String) : M Unit :=
  if compatible τ τ' then report s!"{key}: {τ} ⋢ {τ'}" sample (fatal := false)
  else report s!"INCOMPATIBLE {key}: {τ} vs {τ'}" sample

structure Env where
  stage : String
  decl : Name
  retTy : Expr
  vars : Std.HashMap FVarId VarInfo
  sigs : Std.HashMap Name (Array (Param .impure))
  rets : Std.HashMap Name Expr
  jps : Std.HashMap FVarId (Array (Param .impure))

def claim (e : Env) (kind : String) (site : String) (a : Arg .impure) (expected : Expr) : M Unit := do
  let .fvar x := a | return
  let some i := e.vars[x]? | report s!"{e.stage} {kind}: unbound variable" s!"{e.decl}: {x.name} at {site}"
  unless sub i.ty expected do
    reportTypes s!"{e.stage} {kind}, variable from {i.kind}" i.ty expected
      s!"{e.decl}: {x.name} ({i.origin}) at {site}"

def claimArgs (e : Env) (kind site : String) (as : Array (Arg .impure)) (ps : Array (Param .impure)) :
    M Unit := do
  for a in as, p in ps do claim e kind site a p.type

partial def checkCode (e : Env) : Code .impure → M Unit
  | .let decl k => do
    match decl.value with
    | .fap f as _ | .pap f as _ =>
      let kind := if decl.value matches .fap .. then "call argument" else "pap argument"
      match e.sigs[f]? with
      | some ps => claimArgs e kind s!"{f}" as ps
      | none => unless as.isEmpty do report s!"{e.stage} {kind}: no signature" s!"{e.decl}: {f}"
    | .ctor info as _ =>
      for a in as do claim e "ctor argument" s!"{info.name}" a tobject
    | .reuse _ info _ as _ =>
      for a in as do claim e "reuse argument" s!"{info.name}" a tobject
    | _ => pure ()
    if let .pap f _ _ := decl.value then
      if let (some ps, some rt) := (e.sigs[f]?, e.rets[f]?) then
        let isScalar (t : Expr) := [float, float32, uint8, uint16, uint32, uint64, usize].contains t
        let boxed := (ps.size > 0 && (isScalar rt ||
          ps.any fun p => isScalar p.type || p.borrow || p.type == void)) || ps.size > closureMaxArgs
        if e.stage == "explicitBoxing input" && !boxed then
          modify fun s => { s with paps := s.paps + 1 }
          if rt == erased || [``Array.getInternalBorrowed, ``Array.get!InternalBorrowed,
              ``Array.ugetBorrowed].contains f then
            report s!"{e.stage} pap of a function without boxed version: erased result or borrowing access"
              s!"{e.decl}: {f}"
    checkCode e k
  | .jp decl k => do
    let e := { e with jps := e.jps.insert decl.fvarId decl.params }
    checkCode e decl.value
    checkCode e k
  | .jmp j as => do
    match e.jps[j]? with
    | some ps => claimArgs e "jump argument" s!"jump to {j.name}" as ps
    | none => report s!"{e.stage} jump argument: unknown join point" s!"{e.decl}: {j.name}"
  | .return x => claim e "return" "return" (.fvar x) e.retTy
  | .cases c => do
    let ty := mkConst c.typeName
    modify fun s => { s with discrs := s.discrs + 1 }
    if e.vars[c.discr]?.any (·.ty == ty) then
      modify fun s => { s with discrsExact := s.discrsExact + 1 }
    claim e "cases discriminant" s!"cases on {c.typeName}" (.fvar c.discr) ty
    c.alts.forM (checkCode e ·.getCode)
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .setTag (k := k) .. | .inc (k := k) ..
  | .dec (k := k) .. | .del (k := k) .. => checkCode e k
  | .unreach .. | .fun .. => pure ()

partial def collectCasesTypes (site : String) : Code .impure → M Unit
  | .let _ k | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .setTag (k := k) ..
  | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. => collectCasesTypes site k
  | .jp decl k => do collectCasesTypes site decl.value; collectCasesTypes site k
  | .cases c => do
    modify fun s => { s with casesTyOf := s.casesTyOf + 1 }
    for alt in c.alts do
      if let .ctorAlt info .. := alt then
        let add (ts : Option (Std.HashMap Name String)) :=
          some ((ts.getD {}).insertIfNew c.typeName site)
        modify fun s => { s with ctorTypes := s.ctorTypes.alter info.name add }
    c.alts.forM (collectCasesTypes site ·.getCode)
  | .jmp .. | .return .. | .unreach .. | .fun .. => pure ()

def collectDeclsCasesTypes (stage : String) (decls : Array (Decl .impure)) : M Unit := do
  for decl in decls do
    if let .code c := decl.value then collectCasesTypes s!"{stage}: {decl.name}" c

def checkClaims (stage : String) (decls : Array (Decl .impure)) (sigs : Array (Signature .impure)) :
    M Unit := do
  let rets : Std.HashMap Name Expr := sigs.foldl (fun m s => m.insert s.name s.type) {}
  let sigs : Std.HashMap Name (Array (Param .impure)) :=
    sigs.foldl (fun m s => m.insert s.name s.params) {}
  for decl in decls do
    if let .code c := decl.value then
      checkCode { stage, decl := decl.name, retTy := decl.type, vars := varInfos decl, sigs, rets, jps := {} } c

def checkRetyping (input output : Array (Decl .impure)) : M Unit := do
  for decl in input do
    let some decl' := output.find? (·.name == decl.name) | continue
    let after := varInfos decl'
    for (x, i) in (varInfos decl).toList do
      if let some i' := after[x]? then
        unless sub i.ty i'.ty do
          reportTypes s!"boxing retyping, variable from {i.kind}" i.ty i'.ty
            s!"{decl.name}: {x.name} ({i.origin}, now {i'.origin})"

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: TypeClaimCheck <dump.json>"; return 2
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let go : M Unit := do
    for inv in invocations do
      let name ← liftDec <| decName (← liftDec <| field inv "pass")
      let occurrence ← liftDec <| getNat (← liftDec <| field inv "occurrence")
      let input ← liftDec <| decDecls (← liftDec <| field inv "input")
      let sigs ← liftDec <| (← liftDec <| getArr "sigs" (← liftDec <| field inv "sigs")).mapM decSignature
      collectDeclsCasesTypes s!"{name} {occurrence} input" input
      collectDeclsCasesTypes s!"{name} {occurrence} output"
        (← liftDec <| decDecls (← liftDec <| field inv "output"))
      if name == `pushProj && occurrence == 0 then
        checkClaims "toImpure output" input sigs
      else if name == `explicitBoxing then
        checkClaims "explicitBoxing input" input sigs
        checkRetyping input (← liftDec <| decDecls (← liftDec <| field inv "output"))
  let ((), st) ← go.run {}
  let mut failures := st.failures
  for (ctor, ts) in st.ctorTypes.toList do
    if ts.size > 1 then
      for (tn, site) in ts.toList do
        failures := failures.push
          { key := s!"INCOMPATIBLE cases typeName for constructor {ctor}", sample := s!"{tn} in {site}",
            fatal := true }
  let mut groups : Std.HashMap String (Array String) := {}
  for f in failures do
    groups := groups.alter f.key fun g => some ((g.getD #[]).push f.sample)
  let sorted := groups.toArray.qsort fun a b => a.1 < b.1
  for (key, exs) in sorted do
    IO.println s!"TYPE CLAIM {exs.size}× {key}"
    for ex in exs.extract 0 3 do
      IO.println s!"    {ex}"
  let fatal := failures.filter (·.fatal)
  IO.println s!"{st.discrs} cases discriminant claims checked, {st.discrsExact} equal to the binder type"
  let ambiguous := st.ctorTypes.toArray.filter (·.2.size > 1)
  IO.println s!"{st.paps} partial applications without boxed version checked"
  IO.println s!"CasesTyOf: {st.casesTyOf} cases in all stages, {st.ctorTypes.size} constructors matched, {ambiguous.size} of them by cases on different types"
  IO.println s!"{failures.size - fatal.size} type claims refined by binder types, {fatal.size} incompatible or ill-scoped"
  return if fatal.isEmpty then 0 else 1

end VerifTypeClaimCheck

def main (args : List String) : IO UInt32 := VerifTypeClaimCheck.main args
