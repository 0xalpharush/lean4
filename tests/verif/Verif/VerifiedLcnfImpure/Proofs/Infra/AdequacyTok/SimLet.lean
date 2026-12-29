module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Lift
public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Let
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.HeapLemmas
import all Lean.Compiler.LCNF.Basic

/-! The simulation of `let` instructions typed by `LetTyped`. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}

theorem sim_letTok
    (hG : Δp.AdmitsConsts consts G) (hcs : ∀ c, consts c → S.params c = some #[])
    {retTy : Expr} {V : List FVarId} {J : RcJCtxTok} {Γ Γ' Γ'' : RcCtx} {X : TokCtx}
    {decl : LetDecl .impure} {k : Code .impure}
    (hxΓ : Γ decl.fvarId = none) (hxT : X.toks decl.fvarId = none)
    (hlet : LetTyped S Γ decl.fvarId decl.type decl.value Γ') (hd : Γ'.DropsTo Γ'') (hwf : Γ''.WF)
    (ih : SimGoalTok S consts G Init Δp retTy V J Γ'' (X.bindLet decl.fvarId decl.value) k)
    : SimGoalTok S consts G Init Δp retTy V J Γ X (.let decl k) := by
  obtain ⟨x, n, ty, v⟩ := decl
  dsimp only at hxΓ hxT hlet ih ⊢
  intro Jp Jh ρp ρh σ₀ σ R E tr Qp Qh hX hb hnd hn hfv hbV hj hr hwp
  obtain ⟨gs, ρpg, ρhg, hX⟩ := hX
  simp only [Code.binders, List.mem_cons, List.nodup_cons, forall_eq_or_imp] at hb hnd hbV
  simp only [impureWp_unfold] at hwp
  simp only [heapWp_unfold]
  have hxV : x ∈ V := hbV.1
  have hxg : x ∉ gs.ids := hX.not_ghost hxV
  have hgΓ : ∀ g ∈ gs.ids, Γ g = none := fun g hg => hX.ghost_none hg
  have hxΓg : Γ.withGhosts gs.ids x = none := by rw [RcCtx.withGhosts_of_not_mem hxg]; exact hxΓ
  obtain ⟨xs, hc, hxs⟩ := hX.inv.frame.covers
  have hfvv : ∀ y, LetValue.fv v y → ρpg y = ρp y ∧ ρhg y = ρh y := fun y hy =>
    hX.val_g (hfv y (.inl hy))
  have hW : Weak Γ (Γ''.set x none) := Weak.of_drops hlet.weak hd
  have hdom'' : ∀ y, y ≠ x → (Γ'' y).isSome → ∃ j, Γ y = some j := fun y hyx hy => by
    obtain ⟨j'', hj''⟩ := Option.isSome_iff_exists.1 hy
    obtain ⟨j, hj, -⟩ := hW y j'' (by rw [RcCtx.set_ne _ _ hyx]; exact hj'')
    exact ⟨j, hj⟩
  have htokx : ∀ t, (X.toks t).isSome → t ≠ x := fun t ht h => by subst h; simp [hxT] at ht
  have hvalx : ∀ y, (ρp y).isSome → y ≠ x := fun y hy h => by subst h; simp [hb.1] at hy
  let Kold : Heap.Post := fun tr' r σ' =>
    (∀ i q h', v = .oproj i q h' → (ρh q >>= σ.ctorOf? >>= (·.objs[i]?)) = some r)
      → r.HasTy ty ∧ Heap.Code.Wp S (Heap.ofImpure S consts G Init Δp) Jh (ρh.set x r) tr' Qh k σ'
  have hwpv := Impure.LetValue.wp_oproj_fact hwp
  rw [Impure.LetValue.wp_congr_env (ρ₂ := ρpg) (fun y hy => (hfvv y hy).1.symm)] at hwpv
  have hstep :=
    sim_letValue (Δp := Δp) (K := Kold) hG hcs (hlet.withGhosts hgΓ hxg) hd.withGhosts
      hwf.withGhosts (hX.inv.rebase hxs) hxΓg
      (fun f as h hv hs => hn.1 _ _ _ hv hs)
      hwpv
      (fun _ r h => h.2.1)
      ?_
  · rw [Heap.LetValue.wp_congr_env (ρ₂ := ρh) (fun y hy => (hfvv y hy).2)] at hstep
    exact Heap.LetValue.wp_oproj_fact hstep
  intro tr' pr r σ' ⟨hfp, hty', hk⟩ hrty hkept hinv' hfh
  refine ⟨hrty, ?_⟩
  have hkeep
      : ∀ q b,
        q ≠ x → q ∉ gs.ids → (∃ i, Γ'' q = some i ∧ i.IsRef) → ρh q = some (.ptr b)
          → ∀ rc c,
            σ.heap b = some ⟨rc, .ctor c⟩
              → ∃ rc' c', σ'.heap b = some ⟨rc', .ctor c'⟩ ∧ c'.objs = c.objs := by
    intro q b hqx hqg ⟨i, hi, hir⟩ hqb rc c hbc
    have hm : i.mode ≠ .nonref ∧ i.mode ≠ .token := by
      unfold VarInfo.IsRef at hir; split at hir <;> simp_all
    refine hkept q i b rc c ?_ hm.1 hm.2 (by rw [(hX.ag q hqg).2]; exact hqb) hbc
    rw [RcCtx.set_ne _ _ hqx, RcCtx.withGhosts_of_not_mem hqg]
    exact hi
  refine ih
    ⟨gs, ρpg.set x pr, ρhg.set x r,
      hX.lift (ρp' := ρp.set x pr) (ρh' := ρh.set x r) hc hxs hinv'
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp
          · rw [Impure.ValEnv.set_ne _ _ hyx, Impure.ValEnv.set_ne _ _ hyx, Heap.ValEnv.set_ne _ _ hyx,
              Heap.ValEnv.set_ne _ _ hyx]
            exact hX.ag y hy)
        (fun g hg => by
          have hgx : g ≠ x := fun h => hxg (h ▸ hg)
          exact ⟨Impure.ValEnv.set_ne _ _ hgx, Heap.ValEnv.set_ne _ _ hgx⟩)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; exact hxV
          · obtain ⟨j, hj⟩ := hdom'' y hyx hy; exact hX.domV y (by simp [hj]))
        (fun y i n e ps hy hm p hp => by
          obtain ⟨jp, hjp, -⟩ := hwf y i n e ps hy hm p hp
          by_cases hpx : p = x
          · subst hpx; exact hxV
          · obtain ⟨j, hj⟩ := hdom'' p hpx (by simp [hjp]); exact hX.domV p (by simp [hj]))
        (by simp)
        (fun t ht => by
          cases h : Γ'' t with
          | none => rfl
          | some _ =>
            obtain ⟨j, hj⟩ := hdom'' t (htokx t ht) (by simp [h])
            rw [(hX.tokV t ht).2] at hj
            cases hj)
        (fun t ti hti =>
          have htx := htokx t (by simp [hti])
          ⟨Impure.ValEnv.set_ne _ _ htx, Heap.ValEnv.set_ne _ _ htx⟩)
        (fun t ti f hti hf =>
          let ⟨_, hfb⟩ := (hX.toks t ti hti).flagVal hf
          have hfx := hvalx f (by simp [hfb.1])
          ⟨Impure.ValEnv.set_ne _ _ hfx, Heap.ValEnv.set_ne _ _ hfx⟩)
        (fun y q k' hf => ?_)
        (fun y b hyb => by
          have hyx : y ≠ x := by rintro rfl; simp at hyb
          rw [TokCtx.bindLet_bools_ne _ _ hyx] at hyb
          obtain ⟨h1, h2⟩ := hX.bools y b hyb
          exact ⟨by rw [Impure.ValEnv.set_ne _ _ hyx]; exact h1,
            by rw [Heap.ValEnv.set_ne _ _ hyx]; exact h2⟩)⟩
    (fun z hz => by
      have hzx : z ≠ x := fun h => hnd.1 (h ▸ hz)
      rw [Impure.ValEnv.set_ne _ _ hzx]; exact hb.2 z hz)
    hnd.2 hn.2
    (fun z hz => if hzx : z = x then hzx ▸ hxV else hfv z (.inr ⟨hzx, hz⟩))
    hbV.2 (hj.set hb.1) hr hk
  · by_cases hyx : y = x
    · subst hyx
      rw [TokCtx.bindLet_flds_self] at hf
      cases v <;> simp only [Option.some.injEq, reduceCtorEq] at hf
      rename_i i q h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf
      have hpq := hfp i q h' rfl
      have hqx : q ≠ y := hvalx q (by cases hq : ρp q <;> simp [hq] at hpq ⊢)
      obtain ⟨jq, hjq, -⟩ := LetTyped.oproj_inv hlet
      refine ⟨
        by simp,
        by rw [Impure.ValEnv.set_ne _ _ hqx]; cases hq : ρp q <;> simp [hq] at hpq ⊢,
        fun hcond b hqb => ?_
      ⟩
      rw [Heap.ValEnv.set_ne _ _ hqx] at hqb
      have hfq := hfh i q h' rfl
      rw [hqb] at hfq
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hfq
      obtain ⟨c, hcb, hci⟩ := hfq
      obtain ⟨rc, hbc⟩ : ∃ rc, σ.heap b = some ⟨rc, .ctor c⟩ := by
        simp only [Heap.State.ctorOf?] at hcb
        split at hcb
        · rename_i rc c' hh; cases hcb; exact ⟨rc, hh⟩
        · cases hcb
      have hcond' : ∃ i, Γ'' q = some i ∧ i.IsRef := by
        rcases hcond with h | h
        · exact h
        · simp only [TokCtx.bindLet_toks] at h
          rw [(hX.tokV q h).2] at hjq
          cases hjq
      obtain ⟨rc', c', hbc', hobjs⟩ :=
        hkeep q b hqx (hX.not_ghost (hfv q (.inl rfl))) hcond' hqb rc c hbc
      refine ⟨rc', c', hbc', by rw [hobjs, hci]; simp, ?_⟩
      rw [Impure.ValEnv.set_ne _ _ hqx]
      simpa using hpq
    · rw [TokCtx.bindLet_flds_ne _ _ hyx] at hf
      have hfo := hX.flds y q k' hf
      have hqx := hvalx q hfo.2.1
      refine hX.carry hc hxs hinv' hfo
        ⟨Impure.ValEnv.set_ne _ _ hyx, Heap.ValEnv.set_ne _ _ hyx⟩
        (by rw [Impure.ValEnv.set_ne _ _ hqx]; exact id)
        (by rw [Impure.ValEnv.set_ne _ _ hqx])
        (Heap.ValEnv.set_ne _ _ hqx)
        (fun i'' hi'' hir'' => by
          obtain ⟨i, hi, hle⟩ := hW q i'' (by rw [RcCtx.set_ne _ _ hqx]; exact hi'')
          exact ⟨i, hi, hle.isRef_or_nonref hir''⟩)
        (by simp)
        fun i'' b rc c hi'' hir'' hqb hbc =>
          have hqg : q ∉ gs.ids :=
            let ⟨_, hi, _⟩ := hW q i'' (by rw [RcCtx.set_ne _ _ hqx]; exact hi'')
            hX.ctx_not_ghost hi
          hkeep q b hqx hqg ⟨i'', hi'', hir''⟩ hqb rc c hbc

end

end Lean.Compiler.LCNF.Sem
