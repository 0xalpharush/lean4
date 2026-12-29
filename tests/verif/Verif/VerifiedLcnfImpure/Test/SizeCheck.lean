import Verif.VerifiedLcnfImpure.Test.Serialize

/-!
Checks `Decl.ResetsSized` on the outputs of `explicitRc` recorded by `Test/Dump.lean`: for every
`let t := reset n x`, every `reuse t info _ as` in its continuation has `as.size = n` and
`info.size = n`. Not verified.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/SizeCheck.lean <dump.json>`
-/

open Lean Compiler LCNF Ser

namespace VerifSizeCheck

structure Stats where
  resets : Nat := 0
  reuses : Nat := 0
  bad : Nat := 0
  examples : Array String := #[]

/-- Check the reuses of the token `t` of `reset n` in `c`. -/
partial def visitReuses (decl : Name) (t : FVarId) (n : Nat) (s : Stats) : Code .impure → Stats
  | .let d k =>
    let s := match d.value with
      | .reuse y info _ as =>
        if y != t then s
        else
          let s := { s with reuses := s.reuses + 1 }
          if as.size == n && info.size == n then s
          else
            let msg := s!"{decl}: reuse {info.name} into {d.binderName}: {as.size} arguments, {info.size} fields, reset of {n} fields"
            { s with bad := s.bad + 1, examples := s.examples.push msg }
      | _ => s
    visitReuses decl t n s k
  | .jp d k => visitReuses decl t n (visitReuses decl t n s d.value) k
  | .cases c => c.alts.foldl (fun s a => visitReuses decl t n s a.getCode) s
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => visitReuses decl t n s k
  | _ => s

partial def visit (decl : Name) (s : Stats) : Code .impure → Stats
  | .let d k =>
    let s := match d.value with
      | .reset n _ => visitReuses decl d.fvarId n { s with resets := s.resets + 1 } k
      | _ => s
    visit decl s k
  | .jp d k => visit decl (visit decl s d.value) k
  | .cases c => c.alts.foldl (fun s a => visit decl s a.getCode) s
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => visit decl s k
  | _ => s

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: SizeCheck <dump.json>"; return 2
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let mut s : Stats := {}
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    unless name == `explicitRc do continue
    let output ← liftDec <| decDecls (← liftDec <| field inv "output")
    for decl in output do
      if let .code c := decl.value then
        s := visit decl.name s c
  for e in s.examples do
    IO.eprintln s!"MISSIZED {e}"
  IO.println s!"{s.resets} resets after explicitRc with {s.reuses} reuses, {s.bad} of a different size"
  return if s.bad == 0 then 0 else 1

end VerifSizeCheck

def main (args : List String) : IO UInt32 := VerifSizeCheck.main args
