module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
import all Lean.Compiler.LCNF.Basic

/-!
`elimDeadVars` keeps `Code.SetsFollow`, `Code.CtorsCovered` and `Code.ReuseCovered`: it drops the
sets of an object exactly when it drops the object, since a set does not count as a use of its
target, and the instructions it drops do not lie between an allocation and its sets.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem

/-- The facts about `Code.elimDead c s`. -/
structure CovFacts (c : Code .impure) (r : Code .impure × Used) : Prop where
  follow : ∀ o, Code.SetsFollow o c → Code.SetsFollow o r.1
  notSet : ∀ o, Code.isSet c = false → Code.SetsFollow o c → Code.isSet r.1 = false
  dropped : ∀ a, Code.SetsFollow (some a) c → r.2 a = false → Code.isSet r.1 = false
  kept : ∀ a, Code.SetsFollow (some a) c → r.2 a = true → Code.setsAfter a r.1 = Code.setsAfter a c
  covered
    : ∀ o,
      Code.SetsFollow o c → Code.CtorsCovered c → Code.ReuseCovered c
        → Code.CtorsCovered r.1 ∧ Code.ReuseCovered r.1
  stores : ∀ y, Code.Stores y r.1 → Code.Stores y c
  refDiscr : ∀ y, Code.RefDiscr y r.1 → Code.RefDiscr y c

structure AltsCovFacts (alts : List (Alt .impure)) (r : List (Alt .impure) × Used) : Prop where
  follow : Alts.SetsFollow alts → Alts.SetsFollow r.1
  covered
    : Alts.SetsFollow alts → Alts.CtorsCovered alts → Alts.ReuseCovered alts
      → Alts.CtorsCovered r.1 ∧ Alts.ReuseCovered r.1
  stores : ∀ y, Alts.Stores y r.1 → Alts.Stores y alts
  refDiscr : ∀ y, Alts.RefDiscr y r.1 → Alts.RefDiscr y alts
  hasRef : Alts.HasRefCtor r.1 → Alts.HasRefCtor alts

theorem covFacts_iff (c : Code .impure) (r : Code .impure × Used)
    : CovFacts c r
      ↔ ((∀ o, Code.SetsFollow o c → Code.SetsFollow o r.1)
        ∧ (∀ o, Code.isSet c = false → Code.SetsFollow o c → Code.isSet r.1 = false)
        ∧ (∀ a, Code.SetsFollow (some a) c → r.2 a = false → Code.isSet r.1 = false)
        ∧ (∀ a,
          Code.SetsFollow (some a) c → r.2 a = true → Code.setsAfter a r.1 = Code.setsAfter a c)
        ∧ (∀ o,
          Code.SetsFollow o c → Code.CtorsCovered c → Code.ReuseCovered c
            → Code.CtorsCovered r.1 ∧ Code.ReuseCovered r.1)
        ∧ (∀ y, Code.Stores y r.1 → Code.Stores y c)
        ∧ ∀ y, Code.RefDiscr y r.1 → Code.RefDiscr y c) := ⟨
  fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
  fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩
⟩

theorem altsCovFacts_iff (alts : List (Alt .impure)) (r : List (Alt .impure) × Used)
    : AltsCovFacts alts r
      ↔ ((Alts.SetsFollow alts → Alts.SetsFollow r.1)
        ∧ (Alts.SetsFollow alts → Alts.CtorsCovered alts → Alts.ReuseCovered alts
          → Alts.CtorsCovered r.1 ∧ Alts.ReuseCovered r.1)
        ∧ (∀ y, Alts.Stores y r.1 → Alts.Stores y alts)
        ∧ (∀ y, Alts.RefDiscr y r.1 → Alts.RefDiscr y alts)
        ∧ (Alts.HasRefCtor r.1 → Alts.HasRefCtor alts)) :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

attribute [local grind =] covFacts_iff altsCovFacts_iff

theorem Code.ED.cov
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : CovFacts c (c', s') := by
  induction h using Code.ED.rec (motive_2 := fun alts _ alts' s' _ => AltsCovFacts alts (alts', s'))
    <;> (try simp only [covFacts_iff, Code.ctorsCovered_let_iff, Code.reuseCovered_let_iff])
    <;> grind [coverage, LetValue.safeToElim, Used.insert_iff, collectArg_iff]

theorem Decl.elimDeadVars_cov (decl : Decl .impure)
    : (Decl.SetsFollow decl → Decl.SetsFollow (Decl.elimDeadVars decl))
      ∧ (Decl.SetsFollow decl → Decl.CtorsCovered decl ∧ Decl.ReuseCovered decl
        → Decl.CtorsCovered (Decl.elimDeadVars decl) ∧ Decl.ReuseCovered (Decl.elimDeadVars decl))
      ∧ (Decl.RefDiscrsUnstored decl → Decl.RefDiscrsUnstored (Decl.elimDeadVars decl)) := by
  unfold Decl.SetsFollow Decl.CtorsCovered Decl.ReuseCovered Decl.RefDiscrsUnstored
    Decl.elimDeadVars
  rcases hv : decl.value with c | e <;> simp only [DeclValue.mapCode]
  · have h := (Code.ed_elimDead c fun _ => false).cov
    exact ⟨
      h.follow _,
      fun hs hc => h.covered _ hs hc.1 hc.2,
      fun hu y hy hz => hu y (h.stores y hy) (h.refDiscr y hz)
    ⟩
  · exact ⟨id, fun _ => id, id⟩

end Lean.Compiler.LCNF.ElimDeadSpec
