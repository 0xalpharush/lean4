import Lean.Compiler.LCNF.Basic

/-!
The pass invocations in which the verified translation intentionally differs from the original pass,
because a bug of the original is fixed in the translation. Each entry names the pass, a declaration
of the invocation's input, and the heading of the bug in `BUGS.md`.
-/

open Lean Compiler LCNF

namespace VerifExpectedDiffs

structure ExpectedDiff where
  pass : Name
  decl : Name
  bug : String
  /--
  Whether the output of the original is incorrect, so that the checks of the later passes reject
  the code derived from it, rather than only slower.
  -/
  incorrect : Bool := true

def expectedDiffs : List ExpectedDiff := []

/-- The `BUGS.md` heading of the expected difference of `pass` on `decls`, if any. -/
def expectedDiff? (pass : Name) (decls : Array (Decl .impure)) : Option String :=
  expectedDiffs.findSome? fun d =>
    if d.pass == pass && decls.any (·.name == d.decl) then some d.bug else none

/-- Whether `decls` contains a declaration of an expected difference with an incorrect original. -/
def touchesExpectedDiff (decls : Array (Decl .impure)) : Bool :=
  expectedDiffs.any fun d => d.incorrect && decls.any (·.name == d.decl)

end VerifExpectedDiffs
