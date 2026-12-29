module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.TypedPass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.LCtxDecl
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Code
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureOkMap
import all Lean.Compiler.LCNF.Basic

/-!
`insertResetReuse` keeps the facts that the passes before `explicitBoxing` maintain
(`ImpureOk.resetReuse`), on input without resets.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem ResetReuseProof ExplicitBoxingSpec

theorem Code.RR.refs
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} {f : Name} (h : Code.RR R W c₁ c₂)
    : Code.Refs c₂ f → Code.Refs c₁ f := by
  induction h using
      Code.RR.rec (motive_2 := fun _ _ _ alts₁ alts₂ _ => Alts.Refs alts₂ f → Alts.Refs alts₁ f)
    <;> grind [Code.Refs, Alts.Refs]

theorem Rel.code
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) {c₂ : Code .impure} (hv : d₂.value = .code c₂)
    : ∃ c₁, d₁.value = .code c₁ ∧ Code.RR (fun _ _ => False) (fun _ _ => False) c₁ c₂ := by
  have h := hr.value
  rw [hv] at h
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rw [hv₁] at h
  · exact ⟨c₁, rfl, h⟩
  · exact h.elim

theorem Decl.setsFollow_of_placed
    {st : ImpureStage} {S : Sigs} {d : Decl .impure} (ht : Decl.ImpureTypedInv st S d)
    (hpl : Decl.ResetsPlaced d) (hrr : Decl.ResetsRef d) (hsu : Decl.RefDiscrsUnstored d)
    : Decl.SetsFollow d := by
  unfold Decl.ImpureTypedInv Decl.ResetsPlaced Decl.ResetsRef Decl.RefDiscrsUnstored Decl.SetsFollow
    at *
  rcases hv : d.value with c | e <;> simp only [hv] at ht hpl hrr hsu ⊢
  exact Code.ImpureTypedInv.setsFollow
    (fun y => Code.RefDiscr y c)
    c ht.2.1 hpl (Code.ResetsRef.resetsIn hrr (fun _ _ h => h.elim) fun _ h => h) hsu
    (fun _ h => h.elim)
    (fun _ _ _ => .inl fun _ h => h.elim)

theorem Rel.covered
    {d₁ d₂ : Decl .impure}
    (hr : Rel d₁ d₂) (hc : Decl.CtorsCovered d₁ ∧ Decl.ReuseCovered d₁) (hs : Decl.SetsFollow d₂)
    : Decl.CtorsCovered d₂ ∧ Decl.ReuseCovered d₂ := by
  have hv := hr.value
  unfold Decl.CtorsCovered Decl.ReuseCovered Decl.SetsFollow at *
  rcases hv₁ : d₁.value with c | e <;> rcases hv₂ : d₂.value with c' | e'
    <;> simp only [hv₁, hv₂, DeclValue.RR] at hv hc hs ⊢
  · exact hv.covered hs hc.1 hc.2
  all_goals first | exact hv.elim | exact ⟨trivial, trivial⟩

theorem Rel.refDiscrsUnstored
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (h : Decl.RefDiscrsUnstored d₁)
    : Decl.RefDiscrsUnstored d₂ := by
  have hv := hr.value
  unfold Decl.RefDiscrsUnstored at *
  rcases hv₁ : d₁.value with c | e <;> rcases hv₂ : d₂.value with c' | e'
    <;> simp only [hv₁, hv₂, DeclValue.RR] at hv h ⊢
  · exact fun y hy hz => h y (hv.stores y hy) (hv.refDiscr y hz)
  all_goals first | exact hv.elim | trivial

/--
On input without resets satisfying the facts that the passes before `explicitBoxing` maintain,
`insertResetReuse` keeps these facts.
-/
theorem ImpureOk.resetReuse
    {st : ImpureStage} (hb : st.borrows = false)
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hok : ImpureOk st decls s) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    (h : insertResetReuse.run decls ctx s = .ok (decls', s'))
    : ImpureOk st decls' s' := by
  have hs : ∀ d ∈ decls, Pre d s := ImpureOk.resetReusePre hok
  have hrel := resetReuse_run_rel h hok.wf hpre hs
  have hex : ∀ d' ∈ decls', ∃ d ∈ decls, Rel d d' := fun d' hd' => hrel.exists_of_mem_array hd'
  have hsfr := ImpureOk.resetReuse_frame hok hpre h
  have hl := resetReuse_run_lctx h hok.wf hpre hok.vars fun d hd => ⟨hok.lctx d hd, hok.ngen d hd⟩
  obtain ⟨tyOf, hty⟩ := hok.casesTy
  have hsyn := resetReuse_syn h hok.wf hpre hs hok.ctorArity hty
  have hsu : ∀ d' ∈ decls', Decl.RefDiscrsUnstored d' := fun d' hd' => by
    obtain ⟨d, hd, hr⟩ := hex d' hd'
    exact hr.refDiscrsUnstored (hok.refDiscrsUnstored d hd)
  have hpl := insertResetReuse_run_placed h hok.wf hok.typesClosed hpre hs
  have hsf : ∀ d' ∈ decls', Decl.SetsFollow d' := fun d' hd' =>
    Decl.setsFollow_of_placed (ImpureOk.resetReuse_impureTypedInv hb hok hpre h d' hd') (hpl d' hd')
      (hsyn d' hd').1 (hsu d' hd')
  exact hok.of_rel hex
    (fun _ _ _ hr => hr.name_eq)
    (fun _ _ _ hr c₂ hv₂ f hf =>
      let ⟨c₁, hv₁, hb⟩ := hr.code hv₂; ⟨c₁, hv₁, hb.refs hf⟩)
    hsfr.1 (fun _ h => by rwa [hsfr.2.1])
    (decls_resetReuse_wf hok.wf hrel)
    (by rw [CompilerM.State.sigs_eq hsfr.2.1]; exact ImpureOk.resetReuse_impureTypedInv hb hok hpre h)
    hl.disj
    (fun d' hd' => hl.inl d' (Array.mem_toList_iff.2 hd'))
    (hl.fr.types hok.lctxTypes)
    (fun d' hd' =>
      NGenFresh.of_genRange hok.ngen hl.ngle fun x hx => by
        obtain ⟨d, hd, hr⟩ :=
          AlphaEqv.ListRel.exists_of_mem_right hl.vars (Array.mem_toList_iff.2 hd')
        exact (hr x hx).imp_left fun hxd => ⟨d, Array.mem_toList_iff.1 hd, hxd⟩)
    (letsFresh_step hok.letsFresh (fun d hd => hok.ngen d (Array.mem_toList_iff.1 hd))
      hl.ngle.1 hl.ngle.2 fun x hx => hl.fr.lets x hx)
    (fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      obtain ⟨sig, hsig, hag⟩ := hok.saved d hd
      exact ⟨sig, by rw [hsfr.2.1, hr.name_eq]; exact hsig, hr.impureSigAgrees hag⟩)
    (by rw [hsfr.2.1]; exact hok.sigImpureTypesKnown)
    (by rw [hsfr.2.1]; exact hok.builtinSigs)
    (fun tyOf' hty' d' hd' => (resetReuse_syn h hok.wf hpre hs hok.ctorArity hty' d' hd').2.2.2)
    (fun d' hd' => (hsyn d' hd').2.2.1)
    (fun d' hd' => (hsyn d' hd').2.1)
    (ImpureOk.resetReuse_resetsDead hok hpre h)
    (fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.impureTypesKnown (hok.impureTypesKnown d hd))
    (resetReuse_casesOk h hok.wf hpre hs hok.casesObj)
    (fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.covered (hok.covered d hd) (hsf d' hd'))
    hsf hsu
    (fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.casesTypes (hok.casesImpureTypesKnown d hd))

end Lean.Compiler.LCNF.ResetReuseSpec
