import Verif.VerifiedLcnfImpure.Test.Serialize

/-!
Checks `Decl.SetsUnprojected` on the inputs of `explicitRc` and of `expandResetReuse` recorded by
`Test/Dump.lean`: no `uset x` or `sset x` while a `uproj`, `sproj` or `reset` of `x` is in scope.
On the inputs of `explicitRc` this is the precondition of `explicitRc_setsUnprojected`. Not verified.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/SetCheck.lean <dump.json>`
-/

open Lean Compiler LCNF Ser

namespace VerifSetCheck

structure Stats where
  sets : Nat := 0
  bad : Nat := 0
  examples : Array String := #[]

partial def visit (decl : Name) (ps : List FVarId) (s : Stats) : Code .impure → Stats
  | .let d k =>
    let ps := match d.value with
      | .uproj _ x _ | .sproj _ _ x _ | .reset _ x _ => x :: ps
      | _ => ps
    visit decl ps s k
  | .uset x _ _ k _ | .sset x _ _ _ _ k _ =>
    let s := { s with sets := s.sets + 1 }
    let s := if ps.contains x then
        { s with bad := s.bad + 1, examples := s.examples.push s!"{decl}: set of a projected or reset variable" }
      else s
    visit decl ps s k
  | .jp d k => visit decl ps (visit decl ps s d.value) k
  | .cases c => c.alts.foldl (fun s a => visit decl ps s a.getCode) s
  | .oset _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ =>
    visit decl ps s k
  | _ => s

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: SetCheck <dump.json>"; return 2
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let mut ok := true
  for pass in [`explicitRc, `expandResetReuse] do
    let mut s : Stats := {}
    for inv in invocations do
      let name ← liftDec <| decName (← liftDec <| field inv "pass")
      unless name == pass do continue
      let input ← liftDec <| decDecls (← liftDec <| field inv "input")
      for decl in input do
        if let .code c := decl.value then
          s := visit decl.name [] s c
    for e in s.examples do
      IO.eprintln s!"SET {e}"
    IO.println s!"{s.sets} usets/ssets before {pass}, {s.bad} of a variable with a uproj/sproj/reset of it in scope"
    ok := ok && s.bad == 0
  return if ok then 0 else 1

end VerifSetCheck

def main (args : List String) : IO UInt32 := VerifSetCheck.main args
