module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.SynOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
import all Verif.VerifiedLcnfImpure.Semantics.Heap.Contracts
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Lean.Compiler.LCNF.Basic

/-!
The declarations without parameters in the output of `explicitBoxing` (`Shape.consts_of`): the
output declarations of input declarations without parameters and the new auxiliary declarations,
which the store records without parameters (`Shape.params_of`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem

theorem IsBoxedVersion.not_const
    {d b : Decl .impure} {env : Environment}
    (hb : IsBoxedVersion d b) (hreq : RequiresBoxedVersion env d.toSignature = true)
    : ¬ Decl.IsConst b := fun ⟨h0, _⟩ =>
  RequiresBoxedVersion.params_ne hreq (Array.eq_empty_of_size_eq_zero (hb.params.symm.trans h0))

section
variable
  {env : Environment} {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)}
  {cache : List (AuxDeclCacheKey × Name)} {decls : Array (Decl .impure)}
  {auxs : List (List (Decl .impure))} {outs boxeds : List (Decl .impure)}
  {decls' : Array (Decl .impure)}

/-- A declaration of the output without parameters comes from one of the input or is auxiliary. -/
theorem Shape.consts_of (hshape : Shape env B S cache decls auxs outs boxeds decls')
    : ∀ d ∈ decls',
      Decl.IsConst d
        → (∃ d₁ ∈ decls, d₁.name = d.name ∧ Decl.IsConst d₁)
          ∨ ∃ a ∈ auxs.flatten, a.name = d.name := by
  obtain ⟨Aux, hrel, hlen, -, -, hboxv, hdecls'⟩ := hshape
  intro d hd hc
  have hd'' : d ∈ decls'.toList := by simpa using hd
  rw [hdecls'] at hd''
  rcases List.mem_append.1 hd'' with hpre | hb
  · rcases (perm_pre hlen).mem_iff.1 hpre |> List.mem_append.1 with hda | hout'
    · exact .inr ⟨d, hda, rfl⟩
    · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout'
      obtain ⟨hn, hp, hcode⟩ := hr.name_params_code
      exact .inl ⟨d₁, by simpa using hd₁, hn.symm, hp ▸ hc.1, hcode hc.2⟩
  · obtain ⟨d₀, hd₀, hbv⟩ := hboxv.exists_of_mem_right hb
    exact (hbv.not_const (List.mem_filter.1 hd₀).2 hc).elim

/-- The boxed versions are named after input declarations. -/
theorem Shape.boxed_names (hshape : Shape env B S cache decls auxs outs boxeds decls')
    : ∀ b ∈ boxeds, ∃ d₁ ∈ decls, b.name = mkBoxedName d₁.name := by
  obtain ⟨Aux, hrel, hlen, hauxs, -, hboxv, -⟩ := hshape
  intro b hb
  obtain ⟨o, ho, hbv⟩ := hboxv.exists_of_mem_right hb
  obtain ⟨hopre, hreq⟩ := List.mem_filter.1 ho
  rcases (perm_pre hlen).mem_iff.1 hopre |> List.mem_append.1 with hoa | hout'
  · obtain ⟨as, has, hoa⟩ := List.mem_flatten.1 hoa
    obtain ⟨v, t₁, t₂, -, ⟨hps, -⟩, -⟩ := hauxs as has o hoa
    exact (RequiresBoxedVersion.params_ne hreq hps).elim
  · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout'
    exact ⟨d₁, by simpa using hd₁, hbv.name.trans (by rw [hr.name_params_code.1])⟩

/-- Every output declaration comes from an input declaration, its boxed version, or an auxiliary declaration. -/
theorem Shape.decl_origin (hshape : Shape env B S cache decls auxs outs boxeds decls')
    : ∀ d ∈ decls',
      (∃ d₁ ∈ decls, d₁.name = d.name) ∨ (∃ d₁ ∈ decls, d.name = mkBoxedName d₁.name)
        ∨ ∃ a ∈ auxs.flatten, a.name = d.name := by
  have hbn := hshape.boxed_names
  obtain ⟨Aux, hrel, hlen, -, -, -, hdecls'⟩ := hshape
  intro d hd
  have hd'' : d ∈ decls'.toList := by simpa using hd
  rw [hdecls'] at hd''
  rcases List.mem_append.1 hd'' with hpre | hb
  · rcases (perm_pre hlen).mem_iff.1 hpre |> List.mem_append.1 with hda | hout'
    · exact .inr (.inr ⟨d, hda, rfl⟩)
    · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout'
      exact .inl ⟨d₁, by simpa using hd₁, hr.name_params_code.1.symm⟩
  · exact .inr (.inl (hbn d hb))

/-- The store records the auxiliary declarations without parameters. -/
theorem Shape.aux_params
    (hshape : Shape env B S cache decls auxs outs boxeds decls')
    (hfr : NamesFresh decls auxs boxeds)
    {D : Std.HashMap Name (Decl .impure)} {s' : CompilerM.State}
    (hsv : Saved S D (auxs.flatten ++ boxeds) s')
    : ∀ d ∈ auxs.flatten, s'.sigs.params d.name = some #[] := by
  obtain ⟨Aux, -, -, hauxs, -⟩ := hshape
  intro d hd
  obtain ⟨d', hd', hn, hs, -⟩ := hsv.saved d (List.mem_append_left _ hd)
  have he : d' = d := List.eq_of_nodup_map hfr.nodup hd' (List.mem_append_left _ hd) hn
  subst he
  obtain ⟨as, has, hda⟩ := List.mem_flatten.1 hd
  obtain ⟨v, t₁, t₂, -, ⟨hps, -⟩, -⟩ := hauxs as has d' hda
  simp only [Sigs.params, CompilerM.State.sigs, hs, Option.map_some]
  exact congrArg some hps

/--
A name without parameters in the store before the pass, or of an auxiliary declaration, has no
parameters in the store after it.
-/
theorem Shape.params_of
    (hshape : Shape env B S cache decls auxs outs boxeds decls')
    (hfr : NamesFresh decls auxs boxeds)
    {D : Std.HashMap Name (Decl .impure)} {s' : CompilerM.State}
    (hsv : Saved S D (auxs.flatten ++ boxeds) s')
    (hunsaved : ∀ d ∈ decls, S[mkBoxedName d.name]? = none)
    : ∀ c,
      ((S[c]?).map (·.params) = some #[] ∨ ∃ d ∈ auxs.flatten, d.name = c)
        → s'.sigs.params c = some #[] := by
  intro c hc
  by_cases ha : ∃ d ∈ auxs.flatten, d.name = c
  · obtain ⟨d, hd, rfl⟩ := ha
    exact hshape.aux_params hfr hsv d hd
  · have hc : (S[c]?).map (·.params) = some #[] := hc.resolve_right ha
    by_cases hb : ∃ b ∈ boxeds, b.name = c
    · obtain ⟨b, hb, rfl⟩ := hb
      obtain ⟨d₁, hd₁, hn⟩ := hshape.boxed_names b hb
      rw [hn, hunsaved d₁ hd₁] at hc
      cases hc
    · have hfr' : ∀ d ∈ auxs.flatten ++ boxeds, d.name ≠ c := fun d hd he =>
        (List.mem_append.1 hd).elim (fun hd => ha ⟨d, hd, he⟩) (fun hd => hb ⟨d, hd, he⟩)
      simp only [Sigs.params, CompilerM.State.sigs, hsv.sigsFrame c hfr']
      exact hc

end

end Lean.Compiler.LCNF.ExplicitBoxingSpec
