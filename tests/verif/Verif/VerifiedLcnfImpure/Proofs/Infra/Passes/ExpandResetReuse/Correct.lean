module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureMain
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureMain
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSimReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedMain
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Verif.VerifiedLcnfImpure.Semantics.Heap.Contracts
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Verif.VerifiedLcnfImpure.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
The instructions that `expandResetReuse` inserts keep the calls without arguments, and the output
keeps the names, parameters and types of the declarations (`listRel_declOut_map`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem

/-! ## Nullary calls -/

/-- The instructions that `expandResetReuse` inserts are not calls. -/
theorem inserted_nullaryIn (P : Name → Prop) : Inserted (fun _ => True) (Head.NullaryIn P) where
  jpTy _ := trivial
  casesTy _ := trivial
  mkIf _ _ _ _ := trivial
  reuse _ _ := ⟨fun _ _ _ _ _ hv => (nomatch hv), fun _ _ _ => trivial⟩
  reset _ _ _ _ _ _ _ _ := trivial
  isShared _ _ _ _ _ _ hv := nomatch hv
  oproj _ _ _ _ _ _ _ hv := nomatch hv
  sset _ _ := trivial

/-! ## Correctness -/

theorem listRel_declOut_map
    {L : LetVals} {β : Type}
    (g : Decl .impure → β) (hg : ∀ (d : Decl .impure) v, g { d with value := v } = g d)
    : ∀ {ds ds' : List (Decl .impure)}, AlphaEqv.ListRel (DeclOut L) ds ds' → ds'.map g = ds.map g
  | [], [], _ => rfl
  | d :: ds, d' :: ds', ⟨⟨v, he, _⟩, h⟩ => by
    simp only [List.map_cons, he, hg, listRel_declOut_map g hg h]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

end Lean.Compiler.LCNF.ERSpec
