module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
import all Lean.Compiler.LCNF.Basic

/-!
`insertResetReuse` keeps `Code.CtorsCovered` and `Code.ReuseCovered` if no inserted `reset` comes
between an allocation and its sets, that is, if its output satisfies `Code.SetsFollow`
(`Code.RR.covered`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

theorem Code.RR.not_isSet
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure}
    (h : Code.RR R W c₁ c₂) (hs : Code.SetsFollow none c₂)
    : Code.isSet c₁ = false := by
  induction h using Code.RR.rec (motive_2 := fun _ _ _ _ _ _ => True) <;> grind [coverage]

theorem Code.RR.setsAfter
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RR R W c₁ c₂)
    {o : Option FVarId} (hs : Code.SetsFollow o c₂)
    (r : FVarId)
    : Code.setsAfter r c₂ = Code.setsAfter r c₁ := by
  induction h using Code.RR.rec (motive_2 := fun _ _ _ _ _ _ => True) generalizing o
    <;> grind [coverage, Code.RR.not_isSet]

theorem Code.RR.covered
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RR R W c₁ c₂)
    {o : Option FVarId} (hs : Code.SetsFollow o c₂)
    (hc : Code.CtorsCovered c₁) (hr : Code.ReuseCovered c₁)
    : Code.CtorsCovered c₂ ∧ Code.ReuseCovered c₂ := by
  induction h using
      Code.RR.rec
        (motive_2 := fun _ _ _ alts₁ alts₂ _ =>
          Alts.SetsFollow alts₂ → Alts.CtorsCovered alts₁ → Alts.ReuseCovered alts₁
            → Alts.CtorsCovered alts₂ ∧ Alts.ReuseCovered alts₂)
    generalizing o
  case «let» | reuse =>
    simp only [Code.ctorsCovered_let_iff, Code.reuseCovered_let_iff] at *
    grind [coverage, Code.RR.setsAfter]
  all_goals grind [coverage]

end Lean.Compiler.LCNF.ResetReuseSpec
