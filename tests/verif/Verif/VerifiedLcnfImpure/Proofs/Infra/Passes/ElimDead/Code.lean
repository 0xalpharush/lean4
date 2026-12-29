module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.WF
public import Verif.VerifiedLcnfImpure.Semantics.Impure.Wp

/-!
Facts about the pure specification of `elimDeadVars` that several of its proofs share. A value that
the pass drops produces a result if calls without arguments return (`Impure.Env.NullaryTotal`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem
open Sem.Impure

/-- A value that `elimDead` may drop always produces some result. -/
theorem Impure.LetValue.wp_exists_of_safeToElim
    {sig : Sigs} {Δ : Env} (hΔ : Env.NullaryTotal sig Δ)
    {ρ : ValEnv} {type : Expr} {v : LetValue .impure} {t : Impure.Trace} {K : Impure.Post}
    (hs : v.safeToElim = true) (h : LetValue.wp sig Δ ρ type v t K)
    : ∃ r, K t r := by
  cases v with
  | fvar => simp [LetValue.safeToElim] at hs
  | fap f as =>
    simp only [LetValue.safeToElim, Array.isEmpty_iff] at hs
    subst hs
    obtain ⟨-, P, hP, hK⟩ := h
    obtain ⟨r, hr, ht⟩ := hΔ f t P hP
    exact ⟨r, by simpa using hK [] r hr ht⟩
  | isShared =>
    simp only [LetValue.wp, Option.Holds_bind] at h
    exact ⟨.bool true, by grind⟩
  | proj _ _ _ h' | const _ _ _ h' =>
    nomatch h'
  | _ =>
    simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure] at h
    grind

end Lean.Compiler.LCNF.ElimDeadSpec
