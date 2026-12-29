import Verif.VerifiedLcnfImpure.Test.Serialize

/-!
Checks that the typed Impure level may claim that every value of type `erased` is `.erased`, the value
represented by `lean_box(0)`. On the inputs and outputs of all recorded invocations, every value
flowing into an `erased` let binder, join point or callee parameter (by a jump, call, or partial
application), or result must be `.erased` by a static flow argument: an `erased` argument or let
value, a variable of type `erased`, or a call of a function with result type `erased`. Partial
applications that leave `erased` parameters for a closure application to fill are counted but not
checked. Violations in the `_boxed` versions of functions are counted separately: `mkBoxedVersion`
passes a parameter of type `tobject` to the `erased` parameter of the unboxed version. Not verified.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/ErasedCheck.lean <dump.json>`
-/

open Lean Compiler LCNF Ser ImpureType

namespace VerifErasedCheck

structure Env where
  stage : String
  decl : Name
  retTy : Expr
  vars : Std.HashMap FVarId Expr
  sigs : Std.HashMap Name (Array (Param .impure))
  rets : Std.HashMap Name Expr
  jps : Std.HashMap FVarId (Array (Param .impure)) := {}

structure State where
  flows : Nat := 0
  violations : Array String := #[]
  boxedViolations : Std.HashMap String Nat := {}
  boxedDecls : Std.HashSet Name := {}
  paps : Nat := 0

abbrev M := StateM State

def report (e : Env) (msg : String) : M Unit :=
  if e.decl.isStr && e.decl.getString!.endsWith "_boxed" then
    modify fun s => { s with boxedViolations := s.boxedViolations.alter e.stage (some <| ·.getD 0 + 1),
                             boxedDecls := s.boxedDecls.insert e.decl }
  else
    modify fun s => { s with violations := s.violations.push s!"{e.stage}: {e.decl}: {msg}" }

def count : M Unit := modify fun s => { s with flows := s.flows + 1 }

def erasedArg (e : Env) : Arg .impure → Bool
  | .erased => true
  | .fvar x => e.vars[x]? == some erased

def argStr (e : Env) : Arg .impure → String
  | .erased => "◾"
  | .fvar x => s!"{x.name} : {e.vars[x]?}"

def slots (e : Env) (site : String) (as : Array (Arg .impure)) (ps : Array (Param .impure)) : M Unit := do
  for a in as, p in ps do
    if p.type == erased then
      count
      unless erasedArg e a do report e s!"{argStr e a} passed to erased parameter at {site}"

partial def collectVars (m : Std.HashMap FVarId Expr) : Code .impure → Std.HashMap FVarId Expr
  | .let d k => collectVars (m.insert d.fvarId d.type) k
  | .jp d k =>
    let m := d.params.foldl (fun m p => m.insert p.fvarId p.type) m
    collectVars (collectVars m d.value) k
  | .cases c => c.alts.foldl (fun m a => collectVars m a.getCode) m
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => collectVars m k
  | _ => m

partial def checkCode (e : Env) : Code .impure → M Unit
  | .let d k => do
    match d.value with
    | .fap f as _ | .pap f as _ =>
      if let some ps := e.sigs[f]? then
        slots e s!"{f}" as ps
        if d.value matches .pap .. then
          if (ps.extract as.size ps.size).any (·.type == erased) then
            modify fun s => { s with paps := s.paps + 1 }
    | _ => pure ()
    if d.type == erased then
      count
      let ok := match d.value with
        | .erased => true
        | .fap f .. => e.rets[f]? == some erased
        | _ => false
      unless ok do report e s!"erased let binder {d.fvarId.name}"
    checkCode e k
  | .jp d k => do
    let e := { e with jps := e.jps.insert d.fvarId d.params }
    checkCode e d.value
    checkCode e k
  | .jmp j as => do
    if let some ps := e.jps[j]? then slots e s!"jump to {j.name}" as ps
  | .return x => do
    if e.retTy == erased then
      count
      unless erasedArg e (.fvar x) do report e s!"returned {argStr e (.fvar x)}"
  | .cases c => c.alts.forM (checkCode e ·.getCode)
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => checkCode e k
  | .unreach .. | .fun .. => pure ()

def checkDecls (stage : String) (decls : Array (Decl .impure)) (sigs : Array (Signature .impure)) :
    M Unit := do
  let sigs := sigs ++ decls.map (·.toSignature)
  let rets := sigs.foldl (fun m (s : Signature .impure) => m.insert s.name s.type) {}
  let ps := sigs.foldl (fun m (s : Signature .impure) => m.insert s.name s.params) {}
  for decl in decls do
    if let .code c := decl.value then
      let vars := collectVars (decl.params.foldl (fun m p => m.insert p.fvarId p.type) {}) c
      checkCode { stage, decl := decl.name, retTy := decl.type, vars, sigs := ps, rets } c

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: ErasedCheck <dump.json>"; return 2
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let mut s : State := {}
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    let occ ← liftDec <| getNat (← liftDec <| field inv "occurrence")
    let input ← liftDec <| decDecls (← liftDec <| field inv "input")
    let output ← liftDec <| decDecls (← liftDec <| field inv "output")
    let sigs ← liftDec <| (← liftDec <| getArr "sigs" (← liftDec <| field inv "sigs")).mapM decSignature
    let outSigs ← liftDec <| (← liftDec <| getArr "outSigs" (← liftDec <| field inv "outSigs")).mapM decSignature
    s := ((checkDecls s!"{name} {occ} input" input sigs *> checkDecls s!"{name} {occ} output" output outSigs).run s).2
  for v in s.violations.toList.take 20 do
    IO.eprintln s!"NOT ERASED {v}"
  IO.println s!"{s.flows} flows into erased slots checked, {s.violations.size} not erased"
  let maxBoxed := s.boxedViolations.fold (fun m _ n => max m n) 0
  IO.println s!"expected violations in {s.boxedDecls.size} _boxed versions: {s.boxedViolations.getD "explicitRc 0 input" 0} in the input of explicitRc, at most {maxBoxed} per stage"
  IO.println s!"{s.paps} partial applications leave erased parameters to closure applications"
  return if s.violations.isEmpty then 0 else 1

end VerifErasedCheck

def main (args : List String) : IO UInt32 := VerifErasedCheck.main args
