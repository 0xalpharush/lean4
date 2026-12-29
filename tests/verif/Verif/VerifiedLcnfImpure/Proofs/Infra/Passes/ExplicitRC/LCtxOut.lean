module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv

/-!
`explicitRc` records its output in the local context (`explicitRc_inLCtx`).
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem

public theorem explicitRc_inLCtx
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s') (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl) (hvd : ExplicitBoxingSpec.VarsDisjoint decls)
    (hin : ∀ decl ∈ decls, Decl.InLCtx s.lctx decl)
    : ∀ decl ∈ decls', Decl.InLCtx s'.lctx decl := by
  have hsup := rcSupported_of_rcPre hpre
  have hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl := fun d hd =>
    (hin d hd).2.mono fun c hc => by cases c <;> first | exact trivial | exact ⟨_, hc.1, rfl⟩
  obtain ⟨s'', hrun', -, hin'⟩ := explicitRc_run_lctx decls ctx s hsup hjps
  unfold ExplicitRcSpec.Runs at hrun
  rw [hrun] at hrun'
  cases hrun'
  exact hin' (fun d hd => (hwf.decls d hd).uniqueBinders) hvd hin

end Lean.Compiler.LCNF.ExplicitRcModel
