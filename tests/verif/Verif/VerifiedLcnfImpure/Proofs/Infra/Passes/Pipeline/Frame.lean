module

public import Verif.VerifiedLcnfImpure.Semantics.EndToEnd
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpTypesEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic

/-!
The glue of the end-to-end theorems that belongs to no pass: the facts of `ToImpureOk` about the
environment, the store and the cache and the assumptions on the contracts carry over to the input
of `explicitBoxing` along `PassFrame` (`ToImpureOk.boxingEnv`, `ModuleAssumptions.of_sigTypes`),
and the side conditions of `rc_adequate` on the choice of the constants (`RcSide`) carry over along
the passes after `explicitRc` (`RcSide.of_kept`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec
open Sem.Impure

variable
  {f : Name} {auxs : List (List (Decl .impure))} {env : Environment} {bsigs : Sigs} {Δ : Env}
  {sigs sigs' : Std.HashMap Name (Signature .impure)}

/-! ## Before `explicitBoxing` -/

theorem AuxCacheSound.of_sigTypes
    {cache : List (AuxDeclCacheKey × Name)} (h : AuxCacheSound sigs cache)
    (he : ∀ f : Name, (sigs'[f]?).map sigTypes = (sigs[f]?).map sigTypes)
    : AuxCacheSound sigs' cache := by
  intro d a hm
  obtain ⟨hb, sig, hs, hps, h₁, h₂⟩ := h d a hm
  have hf := he a
  rw [hs] at hf
  obtain ⟨sig', hs', heq⟩ := Option.map_eq_some_iff.1 hf
  simp only [sigTypes, paramTypes, Prod.mk.injEq] at heq
  have hlen := congrArg List.length heq.2
  simp only [List.length_map, Array.length_toList] at hlen
  exact ⟨hb, sig', hs', hlen.trans hps, heq.1 ▸ h₁, heq.1 ▸ h₂⟩

theorem params_empty_of_sigTypes
    (he : (sigs'[f]?).map sigTypes = (sigs[f]?).map sigTypes)
    (h : (sigs[f]?).map (·.params) = some #[])
    : (sigs'[f]?).map (·.params) = some #[] := by
  cases h₁ : sigs[f]? with
  | none => rw [h₁] at h; cases h
  | some sig =>
    cases h₂ : sigs'[f]? with
    | none => rw [h₁, h₂] at he; cases he
    | some sig' =>
      rw [h₁, h₂] at he
      rw [h₁] at h
      simp only [Option.map_some, Option.some.injEq, sigTypes, paramTypes, Prod.mk.injEq] at h he ⊢
      have hl := congrArg List.length he.2
      simp only [List.length_map, Array.length_toList, h] at hl
      exact Array.eq_empty_of_size_eq_zero (by simpa using hl)

theorem typesEq_of_sigTypes (he : ∀ f : Name, (sigs'[f]?).map sigTypes = (sigs[f]?).map sigTypes)
    : Sigs.SameTypes (sigs[·]?) (sigs'[·]?) := by
  have h
      : ∀ f : Name,
        (sigs[f]?).map (fun sig : Signature .impure => paramTypes sig.params)
          = (sigs'[f]?).map (fun sig : Signature .impure => paramTypes sig.params) := by
    intro f
    have := congrArg (Option.map Prod.snd) (he f)
    simpa [Option.map_map, Function.comp_def, sigTypes] using this.symm
  refine ⟨fun f => ?_, fun f => ?_⟩
  · simp only [Sigs.params, Option.map_map]
    exact h f
  · have := congrArg (Option.map Prod.fst) (he f)
    simpa [Sigs.ret, Option.map_map, Function.comp_def, sigTypes] using this.symm

/-- The assumptions on the contracts only depend on the result and parameter types of the store. -/
theorem ExplicitBoxingSpec.ModuleAssumptions.of_sigTypes
    {cache : List (AuxDeclCacheKey × Name)}
    (h : ModuleAssumptions env bsigs cache auxs Δ (sigs[·]?))
    (he : ∀ f : Name, (sigs'[f]?).map sigTypes = (sigs[f]?).map sigTypes)
    : ModuleAssumptions env bsigs cache auxs Δ (sigs'[·]?) := by
  have hex
      : ∀ (f : Name) (sig' : Signature .impure),
        sigs'[f]? = some sig'
          → ∃ sig : Signature .impure,
            sigs[f]? = some sig ∧ sig.type = sig'.type
              ∧ sig.params.toList.map (·.type) = sig'.params.toList.map (·.type) := by
    intro f sig' hs'
    have hf := he f
    rw [hs'] at hf
    obtain ⟨sig, hs, heq⟩ := Option.map_eq_some_iff.1 hf.symm
    simp only [sigTypes, paramTypes, Prod.mk.injEq] at heq
    exact ⟨sig, hs, heq.1, heq.2⟩
  have hst := typesEq_of_sigTypes he
  refine ⟨
    ⟨fun f args t P hΔ sig' hs' => ?_⟩,
    h.noBoxedVals,
    fun f t P hP => ?_,
    fun d a hm t P hw =>
      h.cached d a hm t P (Decl.wp_of_typesEq (typesEq_of_sigTypes fun f => (he f).symm) hw),
    h.boxedConsts,
    h.builtinsSilent,
    h.nullaryConst
  ⟩
  · obtain ⟨sig, hs, -, hp⟩ := hex f sig' hs'
    exact Val.HasTys.of_types_eq hp (h.typed.args f args t P hΔ sig hs)
  · obtain ⟨r, hr, ht⟩ := h.nullaryTotal f t P hP
    exact ⟨r, hr, fun rt hrt => ht rt ((hst.ret f).trans hrt)⟩

/--
The facts of `ToImpureOk` about the environment, the store and the cache before the impure passes
hold at the input of `explicitBoxing`.
-/
theorem _root_.Lean.Compiler.LCNF.Sem.ToImpureOk.boxingEnv
    {d₀ d : Array (Decl .impure)} {s₀ s : CompilerM.State} {c : CompilerM.Context}
    (h₀ : ToImpureOk d₀ s₀ c) (hf : PassFrame d₀ s₀ d s) (hb : BoxingInputOk d s)
    : BoxingEnvOk d s c := by
  have hmem := mem_names_iff hf.names
  have hform : ∀ n, BoxingNameForm n → s.impureSigs[n]? = s₀.impureSigs[n]? := fun n hn =>
    hf.sigs n fun x hx he => (hb.names x hx).2.1 (he ▸ hn)
  have hname₀ : ∀ x ∈ d, ∃ y ∈ d₀, y.name = x.name := fun x hx => (hmem x.name).1 ⟨x, hx, rfl⟩
  refine ⟨
    h₀.phase,
    fun g sig ⟨hnb, sig₁, hs₁, hreq⟩ hs hg => ?_,
    fun x hx => ?_,
    fun g gB h sig hs => h₀.borrowedNames g gB h sig ?_,
    by rw [hf.cache]; exact h₀.cacheNames,
    fun x hx i => ?_,
    by rw [hf.cache]; exact AuxCacheSound.of_sigTypes h₀.cacheSound hf.sigTypes
  ⟩
  · have hg₀ : ∀ y ∈ d₀, y.name ≠ g := fun y hy he => by
      obtain ⟨x, hx, he'⟩ := (hmem g).2 ⟨y, hy, he⟩
      exact hg x hx he'
    dsimp only [CompilerM.State.sigs] at hs₁
    rw [hf.sigs g hg] at hs hs₁
    rw [hf.env] at hreq
    rw [hform _ (.inl ⟨_, rfl⟩)]
    exact h₀.imported g sig ⟨hnb, sig₁, hs₁, hreq⟩ hs hg₀
  · obtain ⟨y, hy, he⟩ := hname₀ x hx
    obtain ⟨h₁, h₂⟩ := h₀.unsaved y hy
    rw [← he, hform _ (.inl ⟨_, rfl⟩)]
    exact ⟨h₁, fun i => by rw [hform _ (.inr ⟨_, _, rfl⟩)]; exact h₂ i⟩
  · rw [← hf.sigs gB fun x hx he => hb.borrowedNames x hx g gB h he]
    exact hs
  · obtain ⟨y, hy, he⟩ := hname₀ x hx
    rw [hf.cache, ← he]
    exact h₀.cacheFresh y hy i

/-! ## After `explicitRc` -/

/--
The facts that `expandResetReuse` and `coalesceRC` establish about their output `d'` and state `s'`
for the input `d` in the state `s`, with the code typed in `RcTypedTok` for the signatures `S`.
-/
structure RcPassOut
    (S : Sigs) (d : Array (Decl .impure)) (s : CompilerM.State) (d' : Array (Decl .impure))
    (s' : CompilerM.State)
    : Prop where
  wf : Decls.WF d'
  impureTypesKnown : ∀ x ∈ d', Decl.ImpureTypesKnown x
  store : StoreEq s s'
  typed : ∀ x ∈ d', Decl.RcTypedTok S x
  sigsKept : SigsKept d d'
  nullaryIn : ∀ P, Decls.NullaryIn P d → Decls.NullaryIn P d'
  refines : ∀ sig, Impure.Refines sig (fun _ => True) d d'

theorem Sem.Code.NullaryIn.nullaryOk
    {S : Sigs} {consts : Name → Prop} {c : Code .impure}
    (h : Code.NullaryIn (fun f => S.params f = some #[]) c)
    : Code.NullaryIn (NullaryOk S consts consts) c := by
  classical
  refine ExplicitBoxingSpec.Code.NullaryIn.mono_refs (fun f _ hf => ?_) h
  by_cases hc : consts f
  · exact .inl hc
  · exact .inr ⟨hc, hf⟩

/--
The side conditions of `rc_adequate` on `decls` for the signature `S` and the constants `consts`
other than the typing: the signatures agree, the constants of `decls` and only names without
parameters are in `consts`, and the calls without arguments are of constants or of declarations
without parameters.
-/
structure RcSide (S : Sigs) (consts : Name → Prop) (decls : Array (Decl .impure)) : Prop where
  agrees : S.Agrees decls
  constsIn : ∀ decl ∈ decls, Decl.IsConst decl → consts decl.name
  constParams : ∀ c, consts c → S.params c = some #[]
  nullary : Decls.NullaryIn (NullaryOk S consts consts) decls

theorem RcSide.of_kept
    {S : Sigs} {consts : Name → Prop} {d d' : Array (Decl .impure)} (h : RcSide S consts d)
    (hk : SigsKept d d') (hn : ∀ P, Decls.NullaryIn P d → Decls.NullaryIn P d')
    : RcSide S consts d' where
  agrees := hk.agrees h.agrees
  constsIn x hx hc := by
    obtain ⟨y, hy, he, hc⟩ := hk.consts x hx hc
    exact he ▸ h.constsIn y hy hc
  constParams := h.constParams
  nullary := hn _ h.nullary

end Lean.Compiler.LCNF
