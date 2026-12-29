module

public import Verif.VerifiedLcnfImpure.Semantics.EndToEnd
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Basic
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Correct
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.RcPre
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.NullaryOut
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.ConstsOut
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.TypesOut
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.CoverOut
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.CoverIn
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.SynOut
import all Lean.Compiler.LCNF.Basic

/-!
The `explicitBoxing` pass (`explicitBoxing_correct`): on input satisfying `BoxingInputOk`, in a
state satisfying `BoxingEnvOk`, its output satisfies the input facts of `explicitRc` and the facts
about its constants and auxiliary declarations that `BoxingOut` collects, and it satisfies the
contracts of the input transported to the closure convention after the pass (`boxingContracts`),
which give the borrowing array accesses the contracts of their originals.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec
open Sem.Impure

/--
The output `d'` in the state `s'` of `explicitBoxing` on `d` in the state `s`, with the auxiliary
declarations `auxs`: the input facts of `explicitRc`; the store agrees with the signatures of the
output; each constant of `d'` comes from a constant of `d` or is an auxiliary declaration; the
names without parameters in the store and the auxiliary declarations have no parameters in the
store afterwards; the auxiliary declarations are output declarations named after input
declarations, saved in the store; and the store saves no new signature that needs a boxed version.
-/
structure BoxingOut
    (d : Array (Decl .impure)) (s : CompilerM.State) (auxs : List (List (Decl .impure)))
    (d' : Array (Decl .impure)) (s' : CompilerM.State)
    : Prop
    extends RcInputOk d' s' where
  agrees : s'.sigs.Agrees d'
  consts
    : ∀ x' ∈ d',
      Decl.IsConst x'
        → (∃ x ∈ d, x.name = x'.name ∧ Decl.IsConst x) ∨ ∃ a ∈ auxs.flatten, a.name = x'.name
  params
    : ∀ c,
      (s.sigs.params c = some #[] ∨ ∃ a ∈ auxs.flatten, a.name = c) → s'.sigs.params c = some #[]
  auxNames
    : ∀ a ∈ auxs.flatten,
      a ∈ d'.toList ∧ ∃ src ∈ d.toList, ∃ i, a.name = src.name ++ (`_boxed_const).appendIndexAfter i
  auxSaved : ∀ a ∈ auxs.flatten, s'.impureDecls[a.name]? = some a
  declOrigin
    : ∀ x' ∈ d',
      (∃ x ∈ d, x.name = x'.name) ∨ (∃ x ∈ d, x'.name = mkBoxedName x.name)
        ∨ ∃ a ∈ auxs.flatten, a.name = x'.name

theorem explicitBoxing_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : ExplicitBoxingSpec.Runs d ctx s d' s') (hb : BoxingInputOk d s)
    (henv : BoxingEnvOk d s ctx)
    : ∃ auxs,
      BoxingOut d s auxs d' s'
        ∧ ∀ Δ,
          ModuleAssumptions s.env s'.sigs s.auxDeclCache auxs Δ s.sigs
            → (∀ f fB, (f, fB) ∈ borrowedVariants → Δ fB = Δ f) → ModuleOk s.sigs Δ d
            → BorrowedContractsAgree (boxingContracts s.env s' auxs Δ)
              ∧ ModuleOk s'.sigs (boxingContracts s.env s' auxs Δ) d' := by
  have hext : ∀ f fB, (f, fB) ∈ borrowedVariants → isExtern s.env fB = true := fun _ _ h =>
    hb.builtinsExtern _ (borrowed_mem_builtinNames h)
  have hsigB
      : ∀ f fB,
        (f, fB) ∈ borrowedVariants
          → ∃ sig, s.impureSigs[fB]? = some sig ∧ sig.name = fB ∧ 0 < sig.params.size := by
    intro f fB h
    obtain ⟨b, hb', rfl, rfl⟩ := mem_borrowedVariants.1 h
    obtain ⟨sig, hs, -, hps⟩ := hb.builtinSigs.1 b hb' b.borrowed (by simp)
    refine ⟨sig, hs, henv.borrowedNames _ _ h sig hs, ?_⟩
    have hlen := congrArg List.length hps
    simp only [List.length_map, Array.length_toList] at hlen
    rw [hlen]
    simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl <;> simp
  have hfresh
      : ∀ x ∈ d, ∀ i,
        s.impureSigs[x.name ++ (`_boxed_const).appendIndexAfter i]? = none
          ∧ ∀ e ∈ s.auxDeclCache, e.2 ≠ x.name ++ (`_boxed_const).appendIndexAfter i :=
    fun x hx i => ⟨(henv.unsaved x hx).2 i, henv.cacheFresh x hx i⟩
  obtain ⟨auxs, boxeds, w', hjps, ⟨outs, hshape⟩, hfr', hsv', hex, hboxeds, haux, h₁⟩ :=
    explicitBoxing_run_refines h hb.wf hb.vars hb.preBoxing hb.names hb.typesClosed hb.extraTypes
      henv.phase hb.boxingPre hb.lctxTypes hb.sigsTypes hb.savedEq hfresh henv.cacheNames
      henv.imported
  obtain ⟨hrcPre, hag, -, hbs, hbi, -⟩ :=
    explicitBoxing_rcPre h hb.wf hb.vars hb.names hb.typesClosed hb.extraTypes henv.phase
      hb.boxingPre hb.lctxTypes hb.sigsTypes hb.typed hb.casesObj hb.resetsDead hb.derivedParamsObj
      hb.savedEq hb.borrowedSigs hb.borrowedNames henv.cacheSound henv.unsaved
      (needsBoxed_borrowed hext hsigB) hex hb.sigImpureTypesKnown hb.builtinSigs hb.impureTypesKnown
      hb.casesImpureTypesKnown
  have haux' := fun x hx => (haux x hx).2
  have hNB := needsBoxed_saved s.env hshape hfr' henv.unsaved hsv' hboxeds
  have hnewForm : ∀ x ∈ auxs.flatten ++ boxeds, BoxingNameForm x.name := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨as, has, hx'⟩ := List.mem_flatten.1 hx
      obtain ⟨src, -, i, hn⟩ := hfr'.auxNames as has x hx'
      exact .inr ⟨_, _, hn⟩
    · obtain ⟨g, hg⟩ := hboxeds x hx
      exact .inl ⟨g, hg⟩
  have hP
      : ∀ x ∈ d, ∀ c,
        x.value = .code c → Code.NullaryIn (fun f => s'.sigs.params f = some #[]) c := by
    intro x hx c hc
    refine Code.NullaryIn.mono_refs (fun f hf h => ?_) ((hb.typed x hx).nullaryIn c hc)
    have hnf := (hb.names x hx).2.2 c hc f hf
    simp only [Sigs.params, CompilerM.State.sigs,
        hsv'.sigsFrame f fun d' hd' he => hnf (he ▸ hnewForm d' hd')]
      at h ⊢
    exact h
  have hA
      : ∀ a v t₁ t₂,
        ((∃ as ∈ auxs, ∃ x ∈ as, x.name = a ∧ BoxConstDecl v t₁ t₂ x)
            ∨ CachedBoxConst s.auxDeclCache a v t₁ t₂)
          → s'.sigs.params a = some #[] := by
    rintro a v t₁ t₂ (⟨as, has, x, hx, rfl, -⟩ | ⟨x, hm, hps, -⟩)
    · exact hshape.aux_params hfr' hsv' x (List.mem_flatten.2 ⟨as, has, hx⟩)
    · have hnew : ∀ x' ∈ auxs.flatten ++ boxeds, x'.name ≠ a := fun x' hx' he => by
        rcases List.mem_append.1 hx' with hx' | hx'
        · obtain ⟨as, has, hx''⟩ := List.mem_flatten.1 hx'
          obtain ⟨src, hsrc, i, hn⟩ := hfr'.auxNames as has x' hx''
          exact henv.cacheFresh src (by simpa using hsrc) i _ hm (by rw [← hn, he])
        · exact henv.cacheNames _ hm (he ▸ hboxeds x' hx')
      simp only [Sigs.params, CompilerM.State.sigs, hsv'.sigsFrame a hnew]
      obtain ⟨-, sig, hs, h0, -⟩ := henv.cacheSound x a hm
      rw [hps] at h0
      rw [hs, Option.map_some]
      exact congrArg some (Array.eq_empty_of_size_eq_zero h0)
  obtain ⟨hvd', hin'⟩ :=
    ExplicitBoxingSpec.explicitBoxing_run_lctx h hb.wf hb.vars hb.preBoxing hb.names hb.typesClosed
      hb.extraTypes henv.phase hb.boxingPre hb.lctxTypes hb.sigsTypes
  refine ⟨
    auxs,
    {
      wf := w'
      rcPre := hrcPre
      jps := hjps
      borrowedSigs := hbs
      builtinSigs := hbi
      vars := hvd'
      lctx := hin' hb.letsFresh
      ngen :=
        ExplicitBoxingSpec.explicitBoxing_run_ngenFresh h hb.wf hb.vars hb.preBoxing hb.names
          hb.typesClosed hb.extraTypes henv.phase hb.boxingPre hb.lctxTypes hb.sigsTypes
      impureTypesKnown :=
        hshape.impureTypesKnown hb.sigImpureTypesKnown hb.typed hb.impureTypesKnown
          hb.casesImpureTypesKnown
      resetsSized := hshape.resetsSized hb.reuseSizes
      reuseCoveredW := hshape.reuseCoveredW hb.typed hb.reuseCoveredW
      setsUnprojected := hshape.setsUnprojected hb.typed
      reusesObject := hshape.reusesObject fun x hx => (hb.typed x hx).reusesObject
      nullary := hshape.nullaryIn hP hA
      agrees := hag
      consts := fun x' hx' hc => hshape.consts_of x' hx' hc
      params := hshape.params_of hfr' hsv' fun x hx => (henv.unsaved x hx).1
      auxNames := haux
      auxSaved := fun a ha => new_savedDecl hfr' hsv' (List.mem_append_left _ ha)
      declOrigin := hshape.decl_origin
    },
    fun Δ hA hBC hp =>
      ⟨borrowedContractsAgree_boxingContracts hb.names haux' hBC hbs, h₁ hNB Δ hA hp⟩
  ⟩

end Lean.Compiler.LCNF
