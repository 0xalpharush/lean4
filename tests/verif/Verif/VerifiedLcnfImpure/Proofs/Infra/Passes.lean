module

public import Verif.VerifiedLcnfImpure.Semantics.Pipeline
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Builtins
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpleGround
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.Visibility
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.Toposort
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.Pipeline.Frame
public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Main
import all Verif.VerifiedLcnfImpure.Semantics.Pipeline
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Basic
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic

/-!
The proof infrastructure of the end-to-end theorem about the impure passes (`impurePipeline`,
`Proofs/Statements/EndToEnd.lean`): `impurePipeline_runs` splits a successful run of the pipeline
into successful runs of its passes, `front_chain` chains the passes up to `explicitRc`, `rc_chain`
the passes up to `coalesceRC` (lifting to the Heap level with `rc_adequate`, `Heap.ModuleOk.withBuiltins`,
and `CoalesceRC`'s heap-level array-exchange proof), and `after_rc` the passes after it.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec

theorem boxingContracts_congr
    {env : Environment} {s s' : CompilerM.State} (h : s'.impureSigs = s.impureSigs)
    : boxingContracts env s' = boxingContracts env s := by
  funext; simp only [boxingContracts, CompilerM.State.sigs_eq h]

/-- A successful run of `impurePipeline` consists of successful runs of its passes. -/
theorem impurePipeline_runs
    {d₀ d' : Array (Decl .impure)} {s₀ s' : CompilerM.State} {c : CompilerM.Context}
    (h : impurePipeline d₀ c s₀ = .ok (d', s'))
    : ∃ (d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ d₁₁ d₁₂ : Array (Decl .impure))
        (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ : CompilerM.State),
      (pushProj 0).run d₀ c s₀ = .ok (d₁, s₁) ∧ insertResetReuse.run d₁ c s₁ = .ok (d₂, s₂)
        ∧ (elimDeadVars (phase := .impure) (occurrence := 0)).run d₂ c s₂ = .ok (d₃, s₃)
        ∧ simpCase.run d₃ c s₃ = .ok (d₄, s₄) ∧ inferBorrow.run d₄ c s₄ = .ok (d₅, s₅)
        ∧ ExplicitBoxingSpec.Runs d₅ c s₅ d₆ s₆ ∧ ExplicitRcSpec.Runs d₆ c s₆ d₇ s₇
        ∧ expandResetReuse.run d₇ c s₇ = .ok (d₈, s₈) ∧ coalesceRC.run d₈ c s₈ = .ok (d₉, s₉)
        ∧ (pushProj 1).run d₉ c s₉ = .ok (d₁₀, s₁₀)
        ∧ detectSimpleGround.run d₁₀ c s₁₀ = .ok (d₁₁, s₁₁)
        ∧ (inferVisibility .impure).run d₁₁ c s₁₁ = .ok (d₁₂, s₁₂)
        ∧ toposortPass.run d₁₂ c s₁₂ = .ok (d', s') := by
  unfold impurePipeline at h
  obtain ⟨_, _, r₁, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₂, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₃, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₄, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₅, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₆, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₇, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₈, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₉, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₁₀, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₁₁, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₁₂, r₁₃⟩ := CompilerM.bind_eq_ok h
  exact ⟨
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    _,
    r₁,
    r₂,
    r₃,
    r₄,
    r₅,
    r₆,
    r₇,
    r₈,
    r₉,
    r₁₀,
    r₁₁,
    r₁₂,
    r₁₃
  ⟩

private theorem builtinSigsAgree_isSome
    {sigs : Std.HashMap Name (Signature .impure)} (h : BuiltinSigsAgree sigs)
    {f : Name} (hf : f ∈ builtinNames) : (sigs[f]?).isSome := by
  simp only [builtinNames, List.mem_append, List.mem_flatMap, List.mem_map] at hf
  rcases hf with ⟨b, hb, hf⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨sig, hs, -⟩ := h.1 b hb f hf
    simp [hs]
  · obtain ⟨sig, hs, -⟩ := h.2 b hb
    simp [hs]

private theorem sigsKept_mem_name
    {d d' : Array (Decl .impure)} (h : SigsKept d d') {x' : Decl .impure} (hx' : x' ∈ d')
    : ∃ x ∈ d, x.name = x'.name := by
  have hm : (x'.name, x'.params, x'.type) ∈ d.toList.map (fun x => (x.name, x.params, x.type)) := by
    rw [← h.sigs]
    exact List.mem_map_of_mem (Array.mem_toList_iff.2 hx')
  obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
  exact ⟨x, Array.mem_toList_iff.1 hx, (Prod.mk.inj he).1⟩

/--
The facts that the passes from the output `d₀` of `toImpure` in the state `s₀` establish about their
output `d` in the state `s`, for the auxiliary declarations `auxs` of `explicitBoxing`.
-/
structure ChainOut
    (d₀ : Array (Decl .impure)) (s₀ : CompilerM.State) (auxs : List (List (Decl .impure)))
    (d : Array (Decl .impure)) (s : CompilerM.State)
    : Prop where
  auxNames
    : ∀ a ∈ auxs.flatten,
      s.impureDecls[a.name]? = some a ∧ (∃ x ∈ d, x.name = a.name)
        ∧ ∃ src ∈ d₀, ∃ i, a.name = src.name ++ (`_boxed_const).appendIndexAfter i
  wf : Decls.WF d
  impureTypesKnown : ∀ x ∈ d, Decl.ImpureTypesKnown x
  builtinSigs : BuiltinSigsAgree s.impureSigs
  noBuiltins : ∀ x ∈ d, x.name ∉ builtinNames
  auxNoBuiltins : ∀ a ∈ auxs.flatten, a.name ∉ builtinNames
  rcSide : ∀ consts, ConstsOk d₀ s₀ auxs consts → RcSide s.sigs consts d
  refines
    : ∀ Δ,
      ModuleAssumptions s₀.env s.sigs s₀.auxDeclCache auxs (Impure.Env.withBuiltins Δ) s₀.sigs
        → Impure.ModuleOk (s₀.sigs) (Impure.Env.withBuiltins Δ) d₀
        → Impure.ModuleOk s.sigs (boxingContracts s₀.env s auxs (Impure.Env.withBuiltins Δ)) d

/-- The passes from the output of `toImpure` to the output of `explicitRc`. -/
private theorem front_chain
    {d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ : Array (Decl .impure)} {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ : CompilerM.State}
    {c : CompilerM.Context} (h₀ : ToImpureOk d₀ s₀ c) (r₁ : (pushProj 0).run d₀ c s₀ = .ok (d₁, s₁))
    (r₂ : insertResetReuse.run d₁ c s₁ = .ok (d₂, s₂))
    (r₃ : (elimDeadVars (phase := .impure) (occurrence := 0)).run d₂ c s₂ = .ok (d₃, s₃))
    (r₄ : simpCase.run d₃ c s₃ = .ok (d₄, s₄)) (r₅ : inferBorrow.run d₄ c s₄ = .ok (d₅, s₅))
    (r₆ : ExplicitBoxingSpec.Runs d₅ c s₅ d₆ s₆) (r₇ : ExplicitRcSpec.Runs d₆ c s₆ d₇ s₇)
    : ∃ auxs,
      ChainOut d₀ s₀ auxs d₇ s₇ ∧ ExpandInputOk d₇ s₇
        ∧ ∀ decl ∈ d₇, Decl.RcTyped s₇.sigs decl := by
  obtain ⟨ok₁, rc₁, f₁, p₁⟩ := pushProj_correct r₁ h₀
  obtain ⟨ok₂, f₂, p₂⟩ := insertResetReuse_correct r₂ ok₁ rc₁
  obtain ⟨ok₃, f₃, p₃⟩ := elimDeadVars_correct r₃ ok₂
  obtain ⟨ok₄, f₄, p₄⟩ := simpCase_correct r₄ ok₃
  obtain ⟨ok₅, f₅, p₅⟩ := inferBorrow_correct r₅ ok₄ h₀.phase
  have f := f₁.trans (f₂.trans (f₃.trans (f₄.trans f₅)))
  have p : ∀ sig, Impure.Refines sig (Impure.Env.NullaryTotal sig) d₀ d₅ := fun sig => by
    have T
        : ∀ {d d' : Array (Decl .impure)},
          Impure.Refines sig (fun _ => True) d d' → Impure.Refines sig (Impure.Env.NullaryTotal sig) d d' :=
      fun h => h.mono fun _ _ => trivial
    exact (T (p₁ sig)).trans ((T (p₂ sig)).trans ((p₃ sig).trans ((T (p₄ sig)).trans (T (p₅ sig)))))
  obtain ⟨auxs, out, b₁⟩ := explicitBoxing_correct r₆ ok₅ (h₀.boxingEnv f ok₅)
  have o₇ := explicitRc_correct r₇ out.toRcInputOk
  rw [f.env, f.cache] at b₁
  have hS := o₇.store.2.1
  have hte := typesEq_of_sigTypes f.sigTypes
  have hauxNoB : ∀ a ∈ auxs.flatten, a.name ∉ builtinNames := fun a ha hmem => by
    obtain ⟨-, src, hsrc, i, hn⟩ := out.auxNames a ha
    obtain ⟨src₀, hsrc₀, hn₀⟩ :=
      (mem_names_iff f.names src.name).1 ⟨src, Array.mem_toList_iff.1 hsrc, rfl⟩
    have hnone := (h₀.unsaved src₀ hsrc₀).2 i
    have hsome := builtinSigsAgree_isSome h₀.builtinSigs hmem
    rw [hn, ← hn₀, hnone] at hsome
    cases hsome
  have hnoB₆ : ∀ x ∈ d₆, x.name ∉ builtinNames := fun x hx hmem => by
    rcases out.declOrigin x hx with ⟨y, hy, he⟩ | ⟨y, hy, he⟩ | ⟨a, ha, he⟩
    · obtain ⟨src₀, hsrc₀, hn₀⟩ := (mem_names_iff f.names y.name).1 ⟨y, hy, rfl⟩
      exact h₀.builtinNames src₀ hsrc₀ (hn₀ ▸ he ▸ hmem)
    · obtain ⟨src₀, hsrc₀, hn₀⟩ := (mem_names_iff f.names y.name).1 ⟨y, hy, rfl⟩
      have hnone := (h₀.unsaved src₀ hsrc₀).1
      have hsome := builtinSigsAgree_isSome h₀.builtinSigs hmem
      rw [he, ← hn₀, hnone] at hsome
      cases hsome
    · exact hauxNoB a ha (he ▸ hmem)
  have hnoB₇ : ∀ x ∈ d₇, x.name ∉ builtinNames := fun x hx => by
    obtain ⟨y, hy, he⟩ := sigsKept_mem_name o₇.sigsKept hx
    exact he ▸ hnoB₆ y hy
  refine ⟨
    auxs,
    ⟨fun a ha => ?_, o₇.wf, o₇.expandInput.impureTypesKnown, hS ▸ out.builtinSigs, hnoB₇, hauxNoB,
      fun consts hside => ?_, ?_⟩,
    o₇.expandInput,
    CompilerM.State.sigs_eq hS ▸ o₇.typed
  ⟩
  · obtain ⟨ha₆, src, hsrc, i, hn⟩ := out.auxNames a ha
    obtain ⟨src₀, hsrc₀, hn₀⟩ :=
      (mem_names_iff f.names src.name).1 ⟨src, Array.mem_toList_iff.1 hsrc, rfl⟩
    exact ⟨
      o₇.store.2.2.1 ▸ out.auxSaved a ha,
      o₇.sigsKept.exists_name (Array.mem_toList_iff.1 ha₆),
      src₀,
      hsrc₀,
      i,
      hn₀ ▸ hn
    ⟩
  · rw [CompilerM.State.sigs_eq hS]
    refine ⟨
      o₇.sigsKept.agrees out.agrees,
      fun x hx hc => ?_,
      fun c hc => ?_,
      fun x hx c hv => (o₇.nullaryIn x hx c hv).nullaryOk
    ⟩
    · obtain ⟨y, hy, he, hc⟩ := o₇.sigsKept.consts x hx hc
      rcases out.consts y hy hc with ⟨z, hz, he', hc⟩ | ⟨a, ha, he'⟩
      · obtain ⟨w, hw, he'', hc⟩ := f.consts z hz hc
        exact he ▸ he' ▸ he'' ▸ hside.constsIn w hw hc
      · exact he ▸ he' ▸ hside.auxConsts a ha
    · exact out.params c
        ((hside.constParams c hc).imp_left (params_empty_of_sigTypes (f.sigTypes c)))
  · rw [CompilerM.State.sigs_eq hS, boxingContracts_congr hS]
    intro Δ hA hp
    obtain ⟨hbc, hp₆⟩ :=
      b₁ (Impure.Env.withBuiltins Δ) (hA.of_sigTypes f.sigTypes) (Impure.Env.withBuiltins_borrowedVariants Δ)
        (Impure.ModuleOk.of_typesEq hte ((p _).plain _ hA.nullaryTotal hp))
    exact o₇.refines.plain _ hbc hp₆

/--
The passes up to `coalesceRC`: `front_chain`, then `expandResetReuse` and `coalesceRC`.
Lifts from the Impure-level semantics through `rc_adequate`, `Heap.ModuleOk.withBuiltins`, and
`CoalesceRC`'s heap-level array-exchange refinement to `Heap.ModuleOk` on `d₉`.
-/
theorem rc_chain
    {d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ : Array (Decl .impure)}
    {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : CompilerM.State} {c : CompilerM.Context}
    (h₀ : ToImpureOk d₀ s₀ c) (r₁ : (pushProj 0).run d₀ c s₀ = .ok (d₁, s₁))
    (r₂ : insertResetReuse.run d₁ c s₁ = .ok (d₂, s₂))
    (r₃ : (elimDeadVars (phase := .impure) (occurrence := 0)).run d₂ c s₂ = .ok (d₃, s₃))
    (r₄ : simpCase.run d₃ c s₃ = .ok (d₄, s₄)) (r₅ : inferBorrow.run d₄ c s₄ = .ok (d₅, s₅))
    (r₆ : ExplicitBoxingSpec.Runs d₅ c s₅ d₆ s₆) (r₇ : ExplicitRcSpec.Runs d₆ c s₆ d₇ s₇)
    (r₈ : expandResetReuse.run d₇ c s₇ = .ok (d₈, s₈)) (r₉ : coalesceRC.run d₈ c s₈ = .ok (d₉, s₉))
    : ∃ auxs,
      (∀ a ∈ auxs.flatten,
          s₉.impureDecls[a.name]? = some a ∧ (∃ x ∈ d₉, x.name = a.name)
            ∧ ∃ src ∈ d₀, ∃ i, a.name = src.name ++ (`_boxed_const).appendIndexAfter i)
        ∧ Decls.WF d₉
        ∧ (∀ x ∈ d₉, Decl.ImpureTypesKnown x)
        ∧ ∀ Δ consts G,
          let Δb := Impure.Env.withBuiltins Δ
          ModuleAssumptions s₀.env s₉.sigs s₀.auxDeclCache auxs Δb s₀.sigs
            → ConstsOk d₀ s₀ auxs consts
            → Impure.Env.AdmitsConsts (boxingContracts s₀.env s₉ auxs Δb) consts G
            → Impure.ModuleOk s₀.sigs Δb d₀
            → Heap.ModuleOk s₉.sigs
              (Heap.Env.withBuiltins
                (Heap.ofImpure s₉.sigs consts G consts (boxingContracts s₀.env s₉ auxs Δb)))
              d₉ := by
  obtain ⟨auxs, ch, in₇, ht₇⟩ := front_chain h₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇
  have o₈ := expandResetReuse_correct r₈ ch.wf in₇ ht₇
  have hng₈ := expandResetReuse_ngen r₈ ch.wf in₇
  obtain ⟨d_coal, o₉⟩ :=
    coalesceRC_correct r₉ o₈.wf o₈.impureTypesKnown (CompilerM.State.sigs_eq o₈.store.2.1 ▸ o₈.typed) hng₈
  have st := o₈.store.trans o₉.store
  have hBS₈ : BuiltinSigsAgree s₈.impureSigs := o₈.store.2.1 ▸ ch.builtinSigs
  have hnoB₈ : ∀ x ∈ d₈, x.name ∉ builtinNames := fun x hx => by
    obtain ⟨y, hy, he⟩ := sigsKept_mem_name o₈.sigsKept hx
    exact he ▸ ch.noBuiltins y hy
  have hnoB_coal : ∀ x ∈ d_coal, x.name ∉ builtinNames := fun x hx => by
    obtain ⟨y, hy, he⟩ := sigsKept_mem_name o₉.coal_sigsKept hx
    exact he ▸ hnoB₈ y hy
  refine ⟨auxs, fun a ha => ?_, o₉.wf, o₉.impureTypesKnown, fun Δ consts G hA hc hG hp => ?_⟩
  · obtain ⟨hs, ⟨x, hx, hn⟩, hsrc⟩ := ch.auxNames a ha
    obtain ⟨x₈, hx₈, hn₈⟩ := o₈.sigsKept.exists_name hx
    obtain ⟨x₉, hx₉, hn₉⟩ := o₉.names x₈ hx₈
    exact ⟨st.2.2.1 ▸ hs, ⟨x₉, hx₉, hn₉.trans (hn₈.trans hn)⟩, hsrc⟩
  · rw [boxingContracts_congr o₉.store.2.1] at hG ⊢
    rw [CompilerM.State.sigs_eq o₉.store.2.1] at hA ⊢
    have hSide_coal : RcSide s₈.sigs consts d_coal := by
      have hSide₈ : RcSide s₈.sigs consts d₈ := by
        rw [CompilerM.State.sigs_eq o₈.store.2.1]
        exact (ch.rcSide consts hc).of_kept o₈.sigsKept o₈.nullaryIn
      exact hSide₈.of_kept o₉.coal_sigsKept o₉.coal_nullaryIn
    have hImpure_coal : Impure.ModuleOk s₈.sigs (boxingContracts s₀.env s₈ auxs (Impure.Env.withBuiltins Δ)) d_coal := by
      rw [CompilerM.State.sigs_eq o₈.store.2.1] at hA
      have hImpure₇ := ch.refines Δ hA hp
      have hImpure₈ := (o₈.refines _).plain _ trivial hImpure₇
      rw [← boxingContracts_congr o₈.store.2.1, ← CompilerM.State.sigs_eq o₈.store.2.1] at hImpure₈
      exact o₉.coal_impureOk _ hImpure₈
    have hHeap_coal :=
      rc_adequate hSide_coal.agrees hSide_coal.constsIn hSide_coal.constParams o₉.coal_typed
        (fun d hd => (o₉.coal_wf.decls d hd).1) hSide_coal.nullary hG hImpure_coal
    have hHeap_coal_b := Heap.ModuleOk.withBuiltins hBS₈ hnoB_coal ch.auxNoBuiltins hHeap_coal
    exact o₉.heapOk hBS₈ _ hHeap_coal_b

/--
The passes after `coalesceRC` keep the impure store and the names of the declarations, and the
output refines the input at the Heap level.
-/
theorem after_rc
    {d₉ d₁₀ d₁₁ d₁₂ d' : Array (Decl .impure)} {s₉ s₁₀ s₁₁ s₁₂ s' : CompilerM.State}
    {c : CompilerM.Context} (hwf : Decls.WF d₉) (htk : ∀ x ∈ d₉, Decl.ImpureTypesKnown x)
    (r₁₀ : (pushProj 1).run d₉ c s₉ = .ok (d₁₀, s₁₀))
    (r₁₁ : detectSimpleGround.run d₁₀ c s₁₀ = .ok (d₁₁, s₁₁))
    (r₁₂ : (inferVisibility .impure).run d₁₁ c s₁₁ = .ok (d₁₂, s₁₂))
    (r₁₃ : toposortPass.run d₁₂ c s₁₂ = .ok (d', s'))
    : s'.impureSigs = s₉.impureSigs ∧ s'.impureDecls = s₉.impureDecls
      ∧ (∀ x ∈ d₉, ∃ x' ∈ d', x'.name = x.name) ∧ Heap.Refines d₉ d' := by
  obtain ⟨w₁₀, st₁₀, n₁₀, h₁₀⟩ := pushProj_correct_heap r₁₀ hwf htk
  obtain ⟨rfl, e₁₁⟩ := detectSimpleGround_correct r₁₁
  obtain ⟨rfl, e₁₂⟩ := inferVisibility_correct r₁₂
  obtain ⟨-, rfl, hp, -, h₁₃⟩ := toposort_correct r₁₃ w₁₀
  rw [e₁₂, e₁₁]
  refine ⟨st₁₀.2.1, st₁₀.2.2.1, fun x hx => ?_, h₁₀.trans h₁₃⟩
  have hm := List.mem_map_of_mem (f := fun x : Decl .impure => x.name) (Array.mem_toList_iff.2 hx)
  rw [← n₁₀] at hm
  obtain ⟨y, hy, hn⟩ := List.mem_map.1 hm
  exact ⟨y, Array.mem_toList_iff.1 (hp.mem_iff.2 hy), hn⟩

end Lean.Compiler.LCNF
