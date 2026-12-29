module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Step
import all Lean.Compiler.LCNF.Basic

/-!
The simulation of the `let` instructions that `RcTyped` already covers, by the simulation of
`RcTyped` code rebased to the frame extended by the ghosts.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

namespace TokCtx

@[simp]
theorem bindLet_toks (X : TokCtx) (x : FVarId) (v : LetValue .impure)
    : (X.bindLet x v).toks = X.toks :=
  rfl

theorem bindLet_flds_ne (X : TokCtx) {x y : FVarId} (v : LetValue .impure) (h : y ≠ x)
    : (X.bindLet x v).flds y = X.flds y := by
  simp [bindLet, setBool, setFld, h]

theorem bindLet_bools_ne (X : TokCtx) {x y : FVarId} (v : LetValue .impure) (h : y ≠ x)
    : (X.bindLet x v).bools y = X.bools y := by
  simp [bindLet, setBool, setFld, h]

@[simp]
theorem bindLet_bools_self (X : TokCtx) (x : FVarId) (v : LetValue .impure)
    : (X.bindLet x v).bools x = none := by
  simp [bindLet, setBool]

theorem bindLet_flds_self (X : TokCtx) (x : FVarId) (v : LetValue .impure)
    : (X.bindLet x v).flds x
      = match v with
        | .oproj i y _ => some (y, i)
        | _ => none := by
  simp only [bindLet, setBool, setFld]; rfl

end TokCtx

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}

theorem JOkTok.set
    {J : RcJCtxTok} {Jp : Impure.JEnv} {Jh : Heap.JEnv} {E : List Addr} {σ₀ : Heap.State}
    {R : List Heap.Val} {V : List FVarId} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {x : FVarId}
    {pv : Impure.Val} {hv : Heap.Val}
    (hj : JOkTok S consts G Init J Jp Jh E σ₀ R V ρp ρh) (hx : ρp x = none)
    : JOkTok S consts G Init J Jp Jh E σ₀ R V (ρp.set x pv) (ρh.set x hv) := by
  intro j ji hji
  obtain ⟨hwf, hnd, hpV, ρp', ρh', hag, h⟩ := hj j ji hji
  refine ⟨hwf, hnd, hpV, ρp', ρh', fun y hy => ?_, h⟩
  obtain ⟨h1, h2, h3⟩ := hag y hy
  have hyx : y ≠ x := by rintro rfl; rw [hx] at h1; cases h1
  rw [Impure.ValEnv.set_ne _ _ hyx, Heap.ValEnv.set_ne _ _ hyx]
  exact ⟨h1, h2, h3⟩

end

end Lean.Compiler.LCNF.Sem
