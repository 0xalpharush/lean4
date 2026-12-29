module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
import all Lean.Compiler.LCNF.Basic

/-!
`simpCase` keeps `Code.SetsFollow`, `Code.CtorsCovered` and `Code.ReuseCovered`: a `cases` that it
replaces by the code of an alternative is followed by no set, and the code of an alternative does
not start with a set either.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.SimpCaseSpec

open Sem

theorem simplifyCases_of
    {P : Code .impure → Prop}
    (c : Cases .impure) (hu : P (.unreach c.resultType)) (ha : ∀ a ∈ c.alts, P a.getCode)
    (hc : (∀ a ∈ c.alts, P a.getCode) → P (.cases (c.updateAlts (simplifiedAlts c))))
    (hcc : ∀ a ∈ simplifiedAlts c, ∃ a' ∈ c.alts, a.getCode = a'.getCode)
    : P (simplifyCases c) := by
  rcases simplifyCases_cases c with he | ⟨a, ha', he⟩ | he <;> rw [he]
  · exact hu
  · grind
  · exact hc ha

theorem simplifyCases_follow (c : Cases .impure) (h : ∀ a ∈ c.alts, Code.SetsFollow none a.getCode)
    : Code.SetsFollow none (simplifyCases c) := by
  refine simplifyCases_of c trivial h (fun _ => ?_) (fun _ => simplifiedAlts_mem)
  rw [Code.setsFollow_cases, Cases.alts_updateAlts]
  intro a ha
  obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
  exact he' ▸ h a' ha'

theorem simplifyCases_covered
    (c : Cases .impure)
    (h : ∀ a ∈ c.alts, Code.CtorsCovered a.getCode ∧ Code.ReuseCovered a.getCode)
    : Code.CtorsCovered (simplifyCases c) ∧ Code.ReuseCovered (simplifyCases c) := by
  refine simplifyCases_of
    (P := fun c => Code.CtorsCovered c ∧ Code.ReuseCovered c)
    c ⟨trivial, trivial⟩ h
    (fun _ => ?_)
    (fun _ => simplifiedAlts_mem)
  rw [Code.covered_cases, Cases.alts_updateAlts]
  intro a ha
  obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
  exact he' ▸ h a' ha'

theorem simplifyCases_stores (c : Cases .impure) (y : FVarId) (h : Code.Stores y (simplifyCases c))
    : ∃ a ∈ c.alts, Code.Stores y a.getCode := by
  refine Classical.byContradiction fun hn => ?_
  have hn' : ∀ a ∈ c.alts, ¬ Code.Stores y a.getCode := fun a ha hs => hn ⟨a, ha, hs⟩
  refine simplifyCases_of
    (P := fun c => ¬ Code.Stores y c)
    c
    (fun h => h)
    hn'
    (fun _ => ?_)
    (fun _ => simplifiedAlts_mem)
    h
  rw [Code.stores_cases, Cases.alts_updateAlts]
  rintro ⟨a, ha, hs⟩
  obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
  exact hn' a' ha' (he' ▸ hs)

theorem simplifyCases_refDiscr
    (c : Cases .impure) (y : FVarId) (h : Code.RefDiscr y (simplifyCases c))
    : Code.RefDiscr y (.cases c) := by
  rcases c with ⟨tn, rt, d, alts⟩
  rw [Code.refDiscr_cases]
  rcases simplifyCases_cases ⟨tn, rt, d, alts⟩ with he | ⟨a, ha', he⟩ | he <;> rw [he] at h
  · exact h.elim
  · obtain ⟨a', ha'', he'⟩ := simplifiedAlts_mem ha'
    exact .inr ⟨a', ha'', he' ▸ h⟩
  · have hu
        : (Cases.updateAlts ⟨tn, rt, d, alts⟩ (simplifiedAlts ⟨tn, rt, d, alts⟩))
          = ⟨tn, rt, d, simplifiedAlts ⟨tn, rt, d, alts⟩⟩ :=
      rfl
    rw [hu, Code.refDiscr_cases] at h
    rcases h with ⟨rfl, info, k, hk, hm, hi⟩ | ⟨a, ha, hs⟩
    · rcases simplifiedAlts_mem' hm with hm | ⟨_, _, he⟩
      · exact .inl ⟨rfl, info, k, hk, hm, hi⟩
      · cases he
    · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
      exact .inr ⟨a', ha', he' ▸ hs⟩

/-- The facts about `Code.simpCase c`. -/
structure CovFacts (c c' : Code .impure) : Prop where
  follow : ∀ o, Code.SetsFollow o c → Code.SetsFollow o c'
  sets : ∀ o r, Code.SetsFollow o c → Code.setsAfter r c' = Code.setsAfter r c
  covered
    : ∀ o,
      Code.SetsFollow o c → Code.CtorsCovered c → Code.ReuseCovered c
        → Code.CtorsCovered c' ∧ Code.ReuseCovered c'
  stores : ∀ y, Code.Stores y c' → Code.Stores y c
  refDiscr : ∀ y, Code.RefDiscr y c' → Code.RefDiscr y c

theorem covFacts_iff (c c' : Code .impure)
    : CovFacts c c'
      ↔ ((∀ o, Code.SetsFollow o c → Code.SetsFollow o c')
        ∧ (∀ o r, Code.SetsFollow o c → Code.setsAfter r c' = Code.setsAfter r c)
        ∧ (∀ o,
          Code.SetsFollow o c → Code.CtorsCovered c → Code.ReuseCovered c
            → Code.CtorsCovered c' ∧ Code.ReuseCovered c')
        ∧ (∀ y, Code.Stores y c' → Code.Stores y c)
        ∧ ∀ y, Code.RefDiscr y c' → Code.RefDiscr y c) :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

attribute [local grind =] covFacts_iff

theorem CovFacts.trans {c₁ c₂ c₃ : Code .impure} (h₁ : CovFacts c₁ c₂) (h₂ : CovFacts c₂ c₃)
    : CovFacts c₁ c₃ := ⟨
  fun o hs => h₂.follow o (h₁.follow o hs),
  fun o r hs => (h₂.sets o r (h₁.follow o hs)).trans (h₁.sets o r hs),
  fun o hs hc hr => let h := h₁.covered o hs hc hr; h₂.covered o (h₁.follow o hs) h.1 h.2,
  fun y hy => h₁.stores y (h₂.stores y hy),
  fun y hy => h₁.refDiscr y (h₂.refDiscr y hy)
⟩

theorem CovFacts.simplify (c : Cases .impure) : CovFacts (.cases c) (simplifyCases c) := by
  have hf : ∀ o, Code.SetsFollow o (.cases c) → Code.SetsFollow none (simplifyCases c) :=
    fun o hs => simplifyCases_follow c ((Code.setsFollow_cases o c).1 hs)
  refine ⟨
    fun o hs => (hf o hs).of_not_isSet (hf o hs).not_isSet,
    fun o r hs => ?_,
    fun _ _ hc hr => simplifyCases_covered c ((Code.covered_cases c).1 ⟨hc, hr⟩),
    fun y hy => (Code.stores_cases y c).2 (simplifyCases_stores c y hy),
    fun y hy => simplifyCases_refDiscr c y hy
  ⟩
  rw [Code.setsAfter_of_not_isSet (hf o hs).not_isSet]
  rfl

theorem CovFacts.cases
    {tn : Name} {rt : Expr} {d : FVarId} {alts alts' : List (Alt .impure)}
    (h : AltsRel (fun _ => CovFacts) alts alts')
    : CovFacts (.cases ⟨tn, rt, d, ⟨alts⟩⟩) (.cases ⟨tn, rt, d, ⟨alts'⟩⟩) := by
  have hm
      : ∀ {a'},
        a' ∈ (⟨alts'⟩ : Array (Alt .impure))
          → ∃ a ∈ (⟨alts⟩ : Array (Alt .impure)), CovFacts a.getCode a'.getCode :=
    AltsRel.exists_of_mem_array (as := ⟨alts⟩) h
  refine ⟨fun o hs => ?_, fun _ _ _ => rfl, fun o hs hc hr => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · grind [Code.setsFollow_cases]
  · grind [Code.setsFollow_cases, Code.covered_cases]
  · grind [Code.stores_cases]
  · rw [Code.refDiscr_cases] at hy ⊢
    rcases hy with ⟨rfl, info, k', h', hk, hi⟩ | ⟨a', ha', hy⟩
    · obtain ⟨k, hk', hm'⟩ := h.ctor_mem_right (by simpa using hk)
      exact .inl ⟨rfl, info, k, hk', by simpa using hm', hi⟩
    · grind

theorem Code.SC.cov {c c' : Code .impure} (h : Code.SC c c') : CovFacts c c' := by
  induction h using
    Code.SC.rec (motive_2 := fun as as' _ => AltsRel (fun _ => CovFacts) as as') with
  | cases _ ih => exact (CovFacts.cases ih).trans (CovFacts.simplify _)
  | let_ _ ih =>
    simp only [covFacts_iff, Code.ctorsCovered_let_iff, Code.reuseCovered_let_iff]
    grind [coverage]
  | nil => trivial
  | ctor _ _ ihk iha => exact ⟨⟨rfl, ihk⟩, iha⟩
  | default _ _ ihk iha => exact ⟨ihk, iha⟩
  | _ => grind [coverage]

theorem Decl.simpCase_cov (decl : Decl .impure)
    : (Decl.SetsFollow decl → Decl.SetsFollow (Decl.simpCase decl))
      ∧ (Decl.SetsFollow decl → Decl.CtorsCovered decl ∧ Decl.ReuseCovered decl
        → Decl.CtorsCovered (Decl.simpCase decl) ∧ Decl.ReuseCovered (Decl.simpCase decl))
      ∧ (Decl.RefDiscrsUnstored decl → Decl.RefDiscrsUnstored (Decl.simpCase decl)) := by
  unfold Decl.SetsFollow Decl.CtorsCovered Decl.ReuseCovered Decl.RefDiscrsUnstored
  rw [Decl.value_simpCase]
  rcases hv : decl.value with c | e <;> simp only [DeclValue.mapCode]
  · have h := (Code.sc_simpCase c).cov
    exact ⟨
      h.follow _,
      fun hs hc => h.covered _ hs hc.1 hc.2,
      fun hu y hy hz => hu y (h.stores y hy) (h.refDiscr y hz)
    ⟩
  · exact ⟨id, fun _ => id, id⟩

end Lean.Compiler.LCNF.SimpCaseSpec
