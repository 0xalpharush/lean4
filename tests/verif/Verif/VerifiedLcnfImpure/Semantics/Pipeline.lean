module

public import Verif.VerifiedLcnfImpure.Passes.PushProj
public import Verif.VerifiedLcnfImpure.Passes.ResetReuse
public import Verif.VerifiedLcnfImpure.Passes.ElimDead
public import Verif.VerifiedLcnfImpure.Passes.SimpCase
public import Verif.VerifiedLcnfImpure.Passes.InferBorrow
public import Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
public import Verif.VerifiedLcnfImpure.Passes.ExplicitRC
public import Verif.VerifiedLcnfImpure.Passes.ExpandResetReuse
public import Verif.VerifiedLcnfImpure.Passes.CoalesceRC
public import Verif.VerifiedLcnfImpure.Passes.SimpleGround
public import Verif.VerifiedLcnfImpure.Passes.Visibility
public import Verif.VerifiedLcnfImpure.Passes.Toposort
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC

/-!
The impure phase of the compiler as far as the end-to-end theorems cover it (`impurePipeline`).
The definition is not exposed, since `explicitBoxing` and `explicitRc` are not.
-/

public section

namespace Lean.Compiler.LCNF

/--
The passes of the impure phase of `builtinPassManager` (`Lean.Compiler.LCNF.Passes`), in its order,
up to `toposortPass`, all in one context as `PassManager.run` runs them under `withPhase .impure`.
The last pass of the phase, `saveImpure`, is not covered.
-/
def impurePipeline (decls : Array (Decl .impure)) : CompilerM (Array (Decl .impure)) := do
  let decls ← (pushProj (occurrence := 0)).run decls
  let decls ← insertResetReuse.run decls
  let decls ← (elimDeadVars (phase := .impure) (occurrence := 0)).run decls
  let decls ← simpCase.run decls
  let decls ← inferBorrow.run decls
  let decls ← explicitBoxing.run decls
  let decls ← explicitRc.run decls
  let decls ← expandResetReuse.run decls
  let decls ← coalesceRC.run decls
  let decls ← (pushProj (occurrence := 1)).run decls
  let decls ← detectSimpleGround.run decls
  let decls ← (inferVisibility (phase := .impure)).run decls
  toposortPass.run decls

end Lean.Compiler.LCNF

end
