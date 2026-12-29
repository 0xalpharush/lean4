/-
Copyright (c) 2022 Henrik Böving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

public import Verif.VerifiedLcnfImpure.Base.PassManager
public import Verif.VerifiedLcnfImpure.Base.PhaseExt
public import Verif.VerifiedLcnfImpure.Base.Internalize

@[expose] public section

namespace Lean.Compiler.LCNF

namespace Pass

def saveImpure : Pass where
  occurrence := 0
  phase := .impure
  phaseOut := .impure
  name := `saveImpure
  run decls := decls.mapM fun decl => do
    let decl ← normalizeFVarIds decl
    decl.saveImpure
    modifyEnv fun env => recordFinalImpureDecl env decl.name
    return decl
  shouldAlwaysRunCheck := true

end Pass

end Lean.Compiler.LCNF
