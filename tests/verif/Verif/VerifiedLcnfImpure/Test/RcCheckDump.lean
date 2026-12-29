import Verif.VerifiedLcnfImpure.Test.RcCheck
import Verif.VerifiedLcnfImpure.Test.ExpectedDiffs

/-!
Runs the ownership checker of `Test/RcCheck.lean` on the outputs of `explicitRc` recorded by
`Test/Dump.lean`. Every variant of an accepted declaration with one `inc` or `dec` removed must be
rejected. The outputs for the expected differences of `Test/ExpectedDiffs.lean` with an incorrect
original come from the unfixed original and must be rejected.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/RcCheckDump.lean <dump.json>`
-/

open Lean Compiler LCNF Ser

namespace VerifRcCheck

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: RcCheck <dump.json>"; return 2
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let mut checked := 0
  let mut failures := 0
  let mut mutants := 0
  let mut accepted := 0
  let mut expected := 0
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    unless name == `explicitRc do continue
    let sigs ← liftDec <| (← liftDec <| getArr "outSigs" (← liftDec <| field inv "outSigs")).mapM decSignature
    let output ← liftDec <| decDecls (← liftDec <| field inv "output")
    let params := sigs.foldl (fun m s => m.insert s.name s.params) {}
    let params := output.foldl (fun m d => m.insert d.name d.params) params
    let ret := sigs.foldl (fun m s => m.insert s.name s.type) {}
    let ret := output.foldl (fun m d => m.insert d.name d.type) ret
    if VerifExpectedDiffs.touchesExpectedDiff output then
      if output.all fun decl => (checkDecl { params, ret } decl).toBool then
        failures := failures + 1
        IO.eprintln s!"ACCEPTED output of the unfixed original for {output.map (·.name)}"
      else
        expected := expected + 1
      continue
    for decl in output do
      checked := checked + 1
      match checkDecl { params, ret } decl with
      | .ok () =>
        if let .code c := decl.value then
          for (what, c') in dropOneRc c do
            mutants := mutants + 1
            if let .ok () := checkDecl { params, ret } { decl with value := .code c' } then
              accepted := accepted + 1
              IO.eprintln s!"ACCEPTED MUTANT of {decl.name} without {what}"
      | .error e =>
        failures := failures + 1
        IO.eprintln s!"REJECTED {decl.name}: {e}"
  IO.println s!"{checked} declarations checked, {failures} rejected"
  IO.println s!"{expected} outputs of the unfixed original rejected as expected (see BUGS.md)"
  IO.println s!"{mutants} variants with one inc or dec removed, {accepted} of them accepted"
  return if failures == 0 then 0 else 1

end VerifRcCheck

def main (args : List String) : IO UInt32 := VerifRcCheck.main args
