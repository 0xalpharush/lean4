module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.LCtx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.SetsFollow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureOkMap
import all Lean.Compiler.LCNF.Basic

/-!
`pushProj` turns the output of `toImpure` into declarations satisfying the facts that the passes
before `explicitBoxing` maintain (`ImpureOk.pushProj`), provided that the name generator generates no
variable that the local context records as a `let` declaration.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine ExplicitBoxingSpec

/-! ## `let` values -/

theorem LetValue.refsVal_rename
    {σ : Ren} {f : Name} {v : LetValue .impure} (h : RefsVal f (LetValue.rename σ v))
    : RefsVal f v := by
  obtain ⟨args, he | he⟩ := h <;> cases v <;> simp_all [LetValue.rename, RefsVal]

/-! ## Declarations -/

theorem Rel.code_right
    {d d' : Decl .impure} (hr : Rel d d') {c' : Code .impure} (hv : d'.value = .code c')
    : ∃ c σ, d.value = .code c ∧ Code.Renames σ (PushProjSpec.Code.pushProj c) c' := by
  rcases hd : d.value with c | e
  · obtain ⟨c'', hv', hr'⟩ := hr.code (Decl.value_pushProj_code hd)
    rw [hv] at hv'
    cases hv'
    exact ⟨c, _, rfl, hr'⟩
  · have := hr.extern (Decl.value_pushProj_extern hd)
    rw [hv] at this
    cases this

theorem Rel.type_eq {d d' : Decl .impure} (hr : Rel d d') : d'.type = d.type := by
  have := congrArg (·.type) hr.eq
  simpa [Decl.pushProj] using this

theorem Rel.hasLet
    {d d' : Decl .impure} (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hr : Rel d d')
    {c' : Code .impure} (hv : d'.value = .code c')
    {p : LetValue .impure → Prop} (hp : Code.HasLet p c')
    : ∃ c, d.value = .code c ∧ Code.HasLet (fun v => ∃ σ', p (LetValue.rename σ' v)) c := by
  obtain ⟨c, σ, hc, hr'⟩ := hr.code_right hv
  exact ⟨
    c,
    hc,
    (Code.pushProj_irefines (hwf.hygienic hc) (htc.code hc)).hasLet _
      (Code.Renames.hasLet _ _ _ hr' hp)
  ⟩

theorem Rel.refs
    {d d' : Decl .impure} (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hr : Rel d d')
    {c' : Code .impure} (hv : d'.value = .code c')
    {f : Name} (hf : Code.Refs c' f)
    : ∃ c, d.value = .code c ∧ Code.Refs c f := by
  obtain ⟨c, hc, hl⟩ := hr.hasLet hwf htc hv ((Code.refs_iff_hasLet f c').1 hf)
  exact ⟨
    c,
    hc,
    (Code.refs_iff_hasLet f c).2 (Code.HasLet.mono (fun _ ⟨_, h⟩ => LetValue.refsVal_rename h) hl)
  ⟩

/-! ## The pass -/

theorem _root_.Lean.Compiler.LCNF.Sem.ToImpureDeclsOk.letsFresh
    {decls : Array (Decl .impure)} {s : CompilerM.State} (h₀ : ToImpureDeclsOk decls s)
    : LetsFresh s.ngen s.lctx := by
  intro y ⟨i, hi, hy⟩
  cases hl : (s.lctx.letDecls .impure)[y]? with
  | none => rfl
  | some d =>
    obtain ⟨decl, hd, hx⟩ := h₀.lctxLets y d hl
    exact absurd hy (h₀.ngen decl hd y hx i hi)

/--
On the output of `toImpure`, `pushProj` establishes the facts that the passes before
`explicitBoxing` maintain.
-/
theorem ImpureOk.pushProj
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h₀ : ToImpureOk decls s ctx) (h : (pushProj 0).run decls ctx s = .ok (decls', s'))
    : ImpureOk ⟨false, false⟩ decls' s' := by
  have htc := h₀.typesClosed
  have hrel := pushProj_run_rel h h₀.wf htc
  have hex : ∀ d' ∈ decls', ∃ d ∈ decls, Rel d d' := fun d' hd' => hrel.exists_of_mem_array hd'
  have hp :=
    pushProj_run_lctx h h₀.wf htc
      (fun d hd => (h₀.impureTypesKnown d hd).extraTypesClosed.2.1)
      h₀.letsFresh h₀.ngen
  have hsig : s'.impureSigs = s.impureSigs := by rw [hp.eq]
  have henv : s'.env = s.env := by rw [hp.eq]
  have hpre := pushProj_preRC h h₀.wf htc h₀.preRC
  have hsf₀ : ∀ d ∈ decls, Decl.SetsFollow d := fun d hd =>
    Decl.setsFollow_of_preRC (h₀.typedInv d hd) (h₀.preRC d hd)
  obtain ⟨tyOf, hty⟩ := h₀.casesTy
  exact {
    wf := decls_pushProj_wf h₀.wf htc hrel
    typed := by
      rw [CompilerM.State.sigs_eq hsig]
      exact pushProj_impureTypedInv rfl h h₀.wf htc h₀.preRC h₀.typedInv
    names := BoxingNamesFree.of_rel h₀.names hex
      (fun _ _ _ hr => hr.name_eq)
      (fun d _ hd hr _ hv _ hf => hr.refs (h₀.wf.decls d hd) (htc d hd) hv hf)
    vars := hp.disj
    lctx := fun d' hd' => hp.inl d' (Array.mem_toList_iff.2 hd')
    lctxTypes := hp.fr.types h₀.lctxTypes.typesClosed
    ngen := fun d' hd' =>
      NGenFresh.of_genRange h₀.ngen hp.ngle fun x hx =>
        .inr (hp.gen d' (Array.mem_toList_iff.2 hd') x hx)
    letsFresh :=
      letsFresh_step h₀.letsFresh
        (fun d hd => h₀.ngen d (Array.mem_toList_iff.1 hd))
        hp.ngle.1 hp.ngle.2
        fun x hx => hp.fr.lets x hx
    sigsKnown := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact SigsKnown.of_rel
        (by unfold SigsKnown; cases hv : d.value with | code c => exact h₀.sigsKnown d hd c hv | extern => trivial)
        (fun _ h => by rwa [hsig])
        (fun _ hv _ hf => hr.refs (h₀.wf.decls d hd) (htc d hd) hv hf)
    saved := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact ⟨
        d.toSignature,
        by rw [hsig, hr.name_eq]; exact h₀.saved d hd,
        hr.type_eq.symm,
        (Params.Renames.types_eq hr.params).symm
      ⟩
    sigImpureTypesKnown := by rw [hsig]; exact h₀.sigImpureTypesKnown
    builtinSigs := by rw [hsig]; exact h₀.builtinSigs
    builtinNames := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'; rw [hr.name_eq]; exact h₀.builtinNames d hd
    casesTy := ⟨tyOf, pushProj_casesTyOf h h₀.wf htc hty⟩
    ctorArity := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact hr.ctorArity (h₀.wf.decls d hd) (htc d hd) (h₀.ctorArity d hd)
    reuseSizes := fun d' hd' => by
      have := hpre d' hd'
      rw [Decl.preRC_iff] at this
      unfold Decl.ReuseSizes
      rcases hv : d'.value with c | e <;> rw [hv] at this
      · exact Code.reuseSizes_of_letValuesNoMemory this.2
      · trivial
    resetsDead := fun d' hd' => Decl.resetsDead_of_preRC (hpre d' hd')
    impureTypesKnown := pushProj_impureTypesKnown h h₀.wf h₀.impureTypesKnown
    casesObj := pushProj_casesOk h h₀.wf htc h₀.casesObj
    builtinsExtern := by rw [henv]; exact h₀.builtinsExtern
    covered := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact ⟨
        (hr.cover (h₀.wf.decls d hd) (htc d hd) (hsf₀ d hd)).1 (h₀.ctorsCovered d hd),
        Decl.reuseCovered_of_preRC (hpre d' hd')
      ⟩
    setsFollow := fun d' hd' =>
      Decl.setsFollow_of_preRC (pushProj_impureTypedInv rfl h h₀.wf htc h₀.preRC h₀.typedInv d' hd')
        (hpre d' hd')
    refDiscrsUnstored := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact (hr.cover (h₀.wf.decls d hd) (htc d hd) (hsf₀ d hd)).2 (h₀.refDiscrsUnstored d hd)
    casesImpureTypesKnown := pushProj_casesTypes h h₀.wf htc h₀.casesImpureTypesKnown
  }

end Lean.Compiler.LCNF.PushProjSpec
