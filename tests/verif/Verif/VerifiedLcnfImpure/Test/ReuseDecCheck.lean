import Verif.VerifiedLcnfImpure.Test.Serialize

/-!
Checks gap G1 on the inputs and outputs of `explicitRc` recorded by `Test/Dump.lean`: no `dec`
with a constructor annotation (`objs? = some _`) and no `cases` targets a variable bound by `reuse`,
and no `inc` or `dec` with `check = false` targets a variable bound by `reuse` whose type is not
`object`.
This is stronger than `Decl.ReuseUnannotated`, which allows a `cases` on such a variable and both
kinds of instruction in its constructor alternatives. Not verified.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/ReuseDecCheck.lean <dump.json>`
-/

open Lean Compiler LCNF Ser

namespace VerifReuseDecCheck

structure Stats where
  reuses : Nat := 0
  bad : Nat := 0
  examples : Array String := #[]

/-- The variables bound by `reuse` in `c`, or only those whose type is not `object`. -/
partial def reuseVars (nonObj : Bool) (acc : Std.HashSet FVarId) : Code .impure → Std.HashSet FVarId
  | .let d k =>
    let acc := if d.value matches .reuse .. && !(nonObj && d.type == ImpureType.object) then
      acc.insert d.fvarId else acc
    reuseVars nonObj acc k
  | .jp d k => reuseVars nonObj (reuseVars nonObj acc d.value) k
  | .cases c => c.alts.foldl (fun acc a => reuseVars nonObj acc a.getCode) acc
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => reuseVars nonObj acc k
  | _ => acc

partial def visit (decl : Name) (rs ns : Std.HashSet FVarId) (s : Stats) : Code .impure → Stats
  | .let _ k => visit decl rs ns s k
  | .jp d k => visit decl rs ns (visit decl rs ns s d.value) k
  | .cases c =>
    let s := if rs.contains c.discr then
        { s with bad := s.bad + 1, examples := s.examples.push s!"{decl}: cases on a reuse result" }
      else s
    c.alts.foldl (fun s a => visit decl rs ns s a.getCode) s
  | .dec y _ check _ objs? k _ =>
    let s := if objs?.isSome && rs.contains y then
        { s with bad := s.bad + 1, examples := s.examples.push s!"{decl}: annotated dec of a reuse result" }
      else s
    let s := if !check && ns.contains y then
        { s with bad := s.bad + 1, examples := s.examples.push s!"{decl}: unchecked dec of a reuse result" }
      else s
    visit decl rs ns s k
  | .inc y _ check _ k _ =>
    let s := if !check && ns.contains y then
        { s with bad := s.bad + 1, examples := s.examples.push s!"{decl}: unchecked inc of a reuse result" }
      else s
    visit decl rs ns s k
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
  | .del _ k _ => visit decl rs ns s k
  | _ => s

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: ReuseDecCheck <dump.json>"; return 2
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let mut si : Stats := {}
  let mut s : Stats := {}
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    unless name == `explicitRc do continue
    let input ← liftDec <| decDecls (← liftDec <| field inv "input")
    for decl in input do
      if let .code c := decl.value then
        let rs := reuseVars false {} c
        si := visit decl.name rs (reuseVars true {} c) { si with reuses := si.reuses + rs.size } c
    let output ← liftDec <| decDecls (← liftDec <| field inv "output")
    for decl in output do
      if let .code c := decl.value then
        let rs := reuseVars false {} c
        s := visit decl.name rs (reuseVars true {} c) { s with reuses := s.reuses + rs.size } c
  for e in si.examples ++ s.examples do
    IO.eprintln s!"REUSE-DEC {e}"
  IO.println s!"{si.reuses} reuse results before explicitRc, {si.bad} with an annotated dec, a cases or an unchecked inc or dec"
  IO.println s!"{s.reuses} reuse results after explicitRc, {s.bad} with an annotated dec, a cases or an unchecked inc or dec"
  return if si.bad == 0 && s.bad == 0 then 0 else 1

end VerifReuseDecCheck

def main (args : List String) : IO UInt32 := VerifReuseDecCheck.main args
