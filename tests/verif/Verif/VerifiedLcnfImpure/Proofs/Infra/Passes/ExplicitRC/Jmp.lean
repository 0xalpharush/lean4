module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The `jmp` case of the typing proof of `explicitRc`. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

/-- Dropping to the canonical context of a join point, whose variables are typed by `Kj`. -/
theorem ctxOf_dropsTo_sub
    {K Kj : KCtx} {X B B' : FVarId → Prop} {n n' : FVarId → Nat} {pa pa' : FVarId → List FVarId}
    (hsub : KSub Kj K) (hKj : KOk Kj)
    (hnone : ∀ z i, K z = some i → Kj z = none → (i.kind = .obj ∨ i.kind = .token) → n z = 0)
    (hobj : ∀ z i,
      K z = some i → i.kind = .obj → (Kj z).isSome
        → (B' z → B z ∧ n' z = n z ∧ pa' z = pa z) ∧ (B z → ¬ B' z → n' z = 0 → n z = 0)
          ∧ (B z → ¬ B' z → 0 < n' z → n' z = n z) ∧ (¬ B z → ¬ B' z → n' z = n z))
    (htok : ∀ z i, K z = some i → i.kind = .token → (Kj z).isSome → (0 < n z ↔ 0 < n' z))
    : (ctxOf K X B n pa).DropsTo (ctxOf Kj (fun _ => False) B' n' pa') := by
  intro z
  cases hk : K z with
  | none =>
    have hj : Kj z = none := by
      cases hj : Kj z with
      | none => rfl
      | some ij => obtain ⟨_, hi, -⟩ := hsub z ij hj; rw [hk] at hi; cases hi
    simp [ctxOf_none hk, ctxOf_none hj]
  | some i =>
    cases hj : Kj z with
    | none =>
      rw [ctxOf_none hj]
      cases hki : i.kind with
      | nonref => simp [ctxOf_nonref hk hki]
      | persistent => simp [ctxOf_persistent hk hki]
      | token => rw [ctxOf_token_dead hk hki (hnone z i hk hj (.inr hki))]; trivial
      | obj =>
        have hn := hnone z i hk hj (.inl hki)
        by_cases hB : B z
        · rw [ctxOf_borrowed hk hki hB]; exact hn
        · rw [ctxOf_dead hk hki hB hn]; trivial
    | some ij =>
      obtain ⟨i', hi', hty, -, hkind, hctor⟩ := hsub z ij hj
      rw [hk] at hi'
      cases hi'
      have hjs : (Kj z).isSome := by simp [hj]
      have hc : ij.ctor? = none ∨ ij.ctor? = i.ctor? := by grind
      rcases hkind with hkind | ⟨hkn, hkj⟩
      · cases hki : i.kind with
        | nonref =>
          rw [ctxOf_nonref hk hki, ctxOf_nonref hj (hkind ▸ hki)]
          exact ⟨hty.symm, hc, trivial⟩
        | persistent =>
          rw [ctxOf_persistent hk hki, ctxOf_persistent hj (hkind ▸ hki)]
          exact ⟨hty.symm, hc, trivial⟩
        | token =>
          have ht := htok z i hk hki hjs
          rw [ctxOf_token hk hki, ctxOf_token hj (hkind ▸ hki)]
          by_cases hn : 0 < n z
          · rw [ite_eq_left hn, ite_eq_left (ht.1 hn)]; exact ⟨hty.symm, hc, trivial⟩
          · rw [ite_eq_right hn, ite_eq_right (fun h' => hn (ht.2 h'))]; trivial
        | obj =>
          have hkj : ij.kind = .obj := hkind ▸ hki
          obtain ⟨h1, h2, h3, h4⟩ := hobj z i hk hki hjs
          by_cases hB : B z <;> by_cases hB' : B' z
          · obtain ⟨-, hn, hpa⟩ := h1 hB'
            rw [ctxOf_borrowed hk hki hB, ctxOf_borrowed hj hkj hB']
            exact ⟨hty.symm, hc, hn, fun h => h, .inl (by rw [hpa])⟩
          · rw [ctxOf_borrowed hk hki hB]
            by_cases hn' : 0 < n' z
            · have he := h3 hB hB' hn'
              rw [ctxOf_owned hj hkj hB' hn']
              exact ⟨hty.symm, hc, he, by simp, .inr ⟨by omega, rfl⟩⟩
            · rw [ctxOf_dead hj hkj hB' (by omega)]
              exact h2 hB hB' (by omega)
          · exact absurd (h1 hB').1 hB
          · have hn := h4 hB hB'
            by_cases hn0 : 0 < n z
            · rw [ctxOf_owned hk hki hB hn0, ctxOf_owned hj hkj hB' (hn ▸ hn0)]
              exact ⟨hty.symm, hc, hn, by simp, .inl rfl⟩
            · rw [ctxOf_dead hk hki hB (by omega), ctxOf_dead hj hkj hB' (by omega)]; trivial
      · have hp : i.ty.isPossibleRef = true := by
          rw [hty]; exact hKj.possRef z ij hj (by rcases hkj with h | h <;> simp [h])
        rw [ctxOf_nonref hk hkn]
        rcases hkj with hkj | hkj
        · by_cases hB' : B' z
          · rw [ctxOf_borrowed hj hkj hB']
            exact ⟨hty.symm, hc, hp, rfl, fun h => by cases h⟩
          · by_cases hn' : 0 < n' z
            · rw [ctxOf_owned hj hkj hB' hn']
              exact ⟨hty.symm, hc, hp, by simp, fun _ => hn'⟩
            · rw [ctxOf_dead hj hkj hB' (by omega)]; trivial
        · rw [ctxOf_persistent hj hkj]
          exact ⟨hty.symm, hc, hp⟩

theorem backed_unowned
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K) (hK : KOk K)
    {L₀ : LiveVars}
    (hu
      : ∀ z i, K z = some i → i.unowned → i.ty.isPossibleRef = true → L₀.borrows.contains z = true)
    (X : FVarId → Prop)
    : ∀ y i,
      K y = some i → i.unowned
        → (ctxOf K X
          (fun z => L₀.borrows.contains z = true)
          (ownCount L₀) (paOf ctx.derivedValMap)).BackedBy [] y := by
  obtain ⟨rk, hrk⟩ := h.ranked'
  intro y
  induction hn : rk y using Nat.strongRecOn generalizing y with
  | _ m ih =>
    intro i hy hun
    cases hk : i.kind with
    | token => exact absurd hk (hK.unowned y i hy hun)
    | nonref => exact .nonref (ctxOf_nonref hy hk) rfl
    | persistent => exact .persistent (ctxOf_persistent hy hk) rfl
    | obj =>
      have hp := hK.possRef y i hy (by simp [hk])
      refine .obj (ctxOf_borrowed hy hk (hu y i hy hun hp)) rfl fun q hq => ?_
      have hq' : q ∈ parentsOf ctx.derivedValMap y := by simpa [paOf] using hq
      rcases h.unowned y i hy hun hp with hm | ⟨-, -, -, hall⟩
      · rw [(h.uc y hm).2.1] at hq'; simp at hq'
      · obtain ⟨⟨j, hj, hju⟩, hc⟩ := hall q hq'
        exact ih (rk q) (hn ▸ hrk q y hc) q rfl j hj hju

theorem borrowArgsBacked_of {Γ : RcCtx} {backs : FVarId → List FVarId}
    : ∀ {pl : List (Param .impure)} {al : List (Arg .impure)},
      (∀ p a,
          (p, a) ∈ pl.zip al → p.borrow = true → ∀ x, a = .fvar x → Γ.BackedBy (backs p.fvarId) x)
        → BorrowArgsBacked Γ backs pl al
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | p :: pl, a :: al, h => ⟨
    fun hb => by
      rcases Arg.impure_cases a with rfl | ⟨x, rfl⟩
      · trivial
      · exact h p _ (.head _) hb x rfl,
    borrowArgsBacked_of fun p' a' h' => h p' a' (.tail _ h')
  ⟩

theorem borrowArgsUnowned_zip {K : KCtx}
    : ∀ {pl : List (Param .impure)} {al : List (Arg .impure)},
      BorrowArgsUnowned K pl al
        → ∀ p a,
          (p, a) ∈ pl.zip al → p.borrow = true
            → ∀ x, a = .fvar x → ∃ i, K x = some i ∧ (i.kind = .nonref ∨ i.unowned)
  | [], _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _, _ => by simp at h
  | p :: pl, a :: al, ⟨h1, h2⟩, p', a', hm, hb, x, hx => by
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact h1 hb x hx
    · exact borrowArgsUnowned_zip h2 p' a' hm hb x hx

theorem idx_zip
    {ps : Array (Param .impure)} {as : Array (Arg .impure)} {i : Nat}
    (hp : i < ps.size) (ha : i < as.size)
    : (ps[i]!, as[i]!) ∈ ps.toList.zip as.toList := by
  rw [getElem!_pos ps i hp, getElem!_pos as i ha]
  refine List.mem_iff_getElem.2 ⟨i, by simp only [List.length_zip, Array.length_toList]; omega, ?_⟩
  simp

theorem useFacts_args0 {ctx : Context} {K : KCtx} (Lk : LiveVars) (args : Array (Arg .impure))
    : UseFacts K (useArgsF ctx args Lk) Lk args where
  vars z i hz _ := by rw [useArgsF_vars]; exact or_comm
  new z hz := by
    rcases useArgsF_new ctx args Lk z hz with h | ⟨h1, h2, -⟩
    · exact .inl h
    · exact .inr ⟨h2, h1⟩
  mono z i hz hb := useArgsF_mono ctx args Lk z hb

theorem wf0
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K)
    {Lk L : LiveVars}
    (hclosed : ∀ z, Lk.borrows.contains z = true → ∀ p ∈ parentsOf ctx.derivedValMap z, Lk.Mem p)
    (hvars : ∀ z, Lk.vars.contains z = true → L.vars.contains z = true)
    (hnew : ∀ z,
      L.borrows.contains z = true → Lk.borrows.contains z = true ∨ Lk.vars.contains z = false)
    {X : FVarId → Prop}
    : (ctxOf K X
      (fun z => Lk.borrows.contains z = true)
      (ownCount L) (paOf ctx.derivedValMap)).WF := by
  refine ctxOf_wf fun z i hz hk hB p hp => ?_
  have hp' : p ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hp
  obtain ⟨ip, hip, hpr, hnt⟩ := h.key_of_parent hp'
  refine ⟨ip, hip, hnt, fun _ => ?_, not_ignored_of_possibleRef hpr⟩
  by_cases hb : Lk.borrows.contains p = true
  · exact .inl hb
  · have hv : Lk.vars.contains p = true := by
      rcases hclosed z hB p hp' with hm | hm; exact hm; exact absurd hm hb
    refine .inr ?_
    have hLb : L.borrows.contains p = false := by grind
    rw [ownCount_eq (hvars p hv) hLb]
    omega

theorem jmp_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp)
    {j : FVarId} {as : Array (Arg .impure)} (hpre : Code.RcPre S R retTy JK K E (.jmp j as))
    : CodeOk S retTy ctx K E JK J (.jmp j as) (codeF sp jpp ctx (.jmp j as)).1
      (codeF sp jpp ctx (.jmp j as)).2 := by
  obtain ⟨jp, hjp, hsz, hfit, hlive, hbu⟩ := hpre
  have := hJ j
  simp only [hjp] at this
  obtain ⟨Kj, Lj, Dj, hLj, hJj, hjpp, hjl, hKj, hsub, hjlok, hpaj, -, hbor, hucj⟩ := this
  rw [codeF]
  dsimp only
  rw [treeMap_get!_of_get? hLj, hjpp]
  have hscope : ∀ z, Lj.Mem z → (K z).isSome := fun z hz => hJ.scope hjp hLj hz
  have hpre0 : LPre ctx K Lj := by
    refine ⟨hscope, fun z hz p hp => ?_, hbor, fun z i hz hu hp hv => ?_⟩
    · have hkz := hjlok.scope z (.inr hz)
      have := hjlok.closed z hz p (by rw [hpaj z hkz]; simpa [paOf] using hp)
      exact this
    · obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.1 (hjlok.scope z (.inl hv))
      obtain ⟨i', hi', hty, hu', -⟩ := hsub z ij hij
      rw [hz] at hi'
      cases hi'
      exact hjlok.unowned z ij hij (hu'.1 hu) (hty ▸ hp)
  have hL0 := LOk.addBorrowsF h hK hpre0
  have hL0v : ∀ z, (addBorrowsF ctx Lj).vars.contains z = Lj.vars.contains z := fun z => by
    rw [addBorrowsF_vars]
  generalize hL0e : addBorrowsF ctx Lj = L₀ at hL0 hL0v
  have hargK : ∀ y, Arg.fvar y ∈ as → ∃ i, K y = some i ∧ i.kind ≠ .token := fun y hy =>
    toRc_live (hlive _ (Array.mem_toList_iff.2 hy))
  have hLL := hL0.useArgsF h (args := as) fun z hz => by obtain ⟨i, hi, -⟩ := hargK z hz; simp [hi]
  refine ⟨fun z => ?_, hLL, fun j' jp' Lj' hj' hLj' hjt z hz => ?_, ?_⟩
  · rw [useArgsF_vars, hL0v, hjl]
    simp only [Code.LiveIn, JPreCtx.live, hjp, Option.some.injEq, exists_eq_left']
    exact or_comm
  · simp only [Code.JumpsTo] at hjt
    subst hjt
    rw [hLj] at hLj'
    cases hLj'
    refine useArgsF_mem _ _ _ _ ?_
    rw [← hL0e]
    exact addBorrowsF_mem _ _ _ hz
  have hu := useFacts_args0 (ctx := ctx) (K := K) L₀ as
  generalize hL : useArgsF ctx as L₀ = L at hu hLL
  have hnew
      : ∀ z,
        L.borrows.contains z = true → L₀.borrows.contains z = true ∨ L₀.vars.contains z = false :=
    fun z hz => (hu.new z hz).imp id (fun h => h.2)
  refine RcTyped.weaken
    (canon_weaken_borrows
      (B₀ := fun z => L₀.borrows.contains z = true)
      fun z hz => by rw [← hL]; exact useArgsF_mono _ _ _ _ hz)
    (wf0 h hL0.closed (fun z hz => by rw [← hL, useArgsF_vars]; exact .inr hz) hnew) ?_
  refine rc_incs h.infoOk hK (fun y hy hp => ?_) ?_
  · obtain ⟨i, hi, hnt⟩ := hargK y hy
    refine ⟨i, hi, hnt, fun hk => ?_, .inl (hK.possRef y i hi ((h.info hi).possRef.1 hp))⟩
    by_cases hb : L₀.borrows.contains y = true
    · exact .inl hb
    · refine .inr ?_
      have hLv := (hu.vars y i hi hk).2 (.inr hy)
      have hLb : L.borrows.contains y = false := by
        rcases Bool.eq_false_or_eq_true (L.borrows.contains y) with h' | h'
        · rcases hu.new y h' with h'' | ⟨h'', -⟩
          · exact absurd h'' hb
          · exact absurd hy h''
        · exact h'
      rw [ownCount_eq hLv hLb]
      omega
  generalize hpred : (fun i : Nat => !(jp.params[i]!).borrow) = pred
  have hown
      : ∀ y, ownedCnt jp.params.toList as.toList y = getNumConsumptions y as pred := fun y => by
    rw [← hpred, getNumConsumptions_owned y as jp.params hsz]
  have hcw :=
    consumeArgsWith_ctxOf (K := K)
      (B := fun z => L₀.borrows.contains z = true)
      (pa := paOf ctx.derivedValMap) jp.params.toList as.toList
      (fun z => E z ∧ incAmt ctx L₀ as pred z = 0)
      (fun z => ownCount L z + incAmt ctx L₀ as pred z)
      (fun y hy => by
        rw [hown] at hy ⊢
        have ha : Arg.fvar y ∈ as :=
          Classical.byContradiction fun ha => by rw [gnc_zero ha] at hy; omega
        obtain ⟨i, hi, hnt⟩ := hargK y ha
        refine ⟨i, hi, hnt, fun hk => ⟨(hu.countP h.infoOk hi hk).1, .inr ?_⟩⟩
        have := (hu.countP (pred := pred) h.infoOk hi hk).1
        omega)
  have hdec0 : ∀ z, decAmt ctx L₀ as pred z = 0 := by
    intro z
    unfold decAmt
    rw [ite_eq_right]
    rintro ⟨hp, ha, hbp, -, hb⟩
    obtain ⟨i, hi, hai, hpi⟩ := (isBorrowParamAux_iff z as pred).1 hbp
    have hpb : (jp.params[i]!).borrow = true := by rw [← hpred] at hpi; simpa using hpi
    obtain ⟨iz, hiz, hk⟩ := borrowArgsUnowned_zip hbu _ _ (idx_zip (hsz ▸ hi) hi) hpb z hai
    have hkn : iz.kind ≠ .nonref := (h.info hiz).possRef.1 hp
    rcases hk with hk | hk
    · exact hkn hk
    · rw [hL0.unowned z iz hiz hk (hK.possRef z iz hiz hkn)] at hb; cases hb
  have hΓ₁
      : ∀ X₁ : FVarId → Prop,
        ctxOf K X₁
            (fun z => L₀.borrows.contains z = true)
            (fun z =>
              ownCount L z + incAmt ctx L₀ as pred z - ownedCnt jp.params.toList as.toList z)
            (paOf ctx.derivedValMap)
          = ctxOf K X₁
            (fun z => L₀.borrows.contains z = true)
            (ownCount L₀) (paOf ctx.derivedValMap) := by
    intro X₁
    refine ctxOf_congr fun z i hz =>
      ⟨fun hk => ⟨Iff.rfl, ?_, fun _ => rfl, fun _ _ => Iff.rfl⟩, fun hk => ?_⟩
    · rw [hown, (hu.countP h.infoOk hz hk).2, hdec0, Nat.add_zero]
    · have hna : Arg.fvar z ∉ as := fun ha => by
        obtain ⟨i', hi', hnt⟩ := hargK z ha; rw [hz] at hi'; cases hi'; exact hnt hk
      rw [hown, incAmt_of_not_mem hna, gnc_zero hna, Nat.add_zero, Nat.sub_zero]
      refine ownCount_congr ?_
        ⟨fun hb => absurd hk (hLL.noToken z i hb hz), fun hb => absurd hk (hL0.noToken z i hb hz)⟩
      rw [← hL, useArgsF_vars]
      exact ⟨fun h => h.resolve_left hna, .inr⟩
  rw [hΓ₁] at hcw
  have hfit' : ArgsFit
      (ctxOf K
        (fun z => E z ∧ incAmt ctx L₀ as pred z = 0)
        (fun z => L₀.borrows.contains z = true)
        (fun z => ownCount L z + incAmt ctx L₀ as pred z)
        (paOf ctx.derivedValMap))
      jp.params.toList as.toList := by
    refine argsFit_transfer hfit fun y hy i hi => ?_
    obtain ⟨iK, hiK, hty⟩ := toRc_some hi
    obtain ⟨i', hi', hnt⟩ := hargK y (Array.mem_toList_iff.1 hy)
    rw [hiK] at hi'
    cases hi'
    obtain ⟨j, hj, -, hjty, -⟩ :=
      ctxOf_live
        (X := fun z => E z ∧ incAmt ctx L₀ as pred z = 0)
        (pa := paOf ctx.derivedValMap)
        (B := fun z => L₀.borrows.contains z = true)
        (n := fun z => ownCount L z + incAmt ctx L₀ as pred z)
        hiK hnt
        (fun hk => by
          by_cases hb : L₀.borrows.contains y = true
          · exact .inl hb
          · refine .inr ?_
            have hLv := (hu.vars y iK hiK hk).2 (.inr (Array.mem_toList_iff.1 hy))
            have hLb : L.borrows.contains y = false := by
              rcases Bool.eq_false_or_eq_true (L.borrows.contains y) with h' | h'
              · rcases hu.new y h' with h'' | ⟨h'', -⟩
                · exact absurd h'' hb
                · exact absurd (Array.mem_toList_iff.1 hy) h''
              · exact h'
            rw [ownCount_eq hLv hLb]
            omega)
    exact ⟨j, hj, by rw [hjty, hty]⟩
  refine RcTyped.jmp (ji := ⟨jp.params, canon Kj (fun _ => False) Lj Dj, fun _ => []⟩) hJj hsz hfit'
    hcw (borrowArgsBacked_of fun p a hpa hb x hx => ?_) ?_
  · obtain ⟨i, hi, hk⟩ := borrowArgsUnowned_zip hbu p a hpa hb x hx
    rcases hk with hk | hk
    · exact .nonref (ctxOf_nonref hi hk) rfl
    · exact backed_unowned h hK hL0.unowned _ x i hi hk
  · unfold canon
    refine ctxOf_dropsTo_sub hsub hKj
      (fun z i hz hj hk => ?_)
      (fun z i hz hk hj => ?_)
      (fun z i hz hk hj => ?_)
    · rcases Bool.eq_false_or_eq_true (L₀.vars.contains z) with hv | hv
      · rw [hL0v] at hv
        have := hjlok.scope z (.inl hv)
        rw [hj] at this
        cases this
      · rcases Bool.eq_false_or_eq_true (L₀.borrows.contains z) with hb | hb
        · exact ownCount_of_borrows hb
        · exact ownCount_of_not_vars hv
    · obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.1 hj
      have hvv : L₀.vars.contains z = Lj.vars.contains z := hL0v z
      refine ⟨fun hb => ⟨?_, ?_, ?_⟩, fun hb _ _ => ?_, fun hb hb' hn => ?_, fun hb hb' => ?_⟩
      · rw [← hL0e]; exact addBorrowsF_mono _ _ _ hb
      · rw [ownCount_of_borrows hb,
          ownCount_of_borrows (by rw [← hL0e]; exact addBorrowsF_mono _ _ _ hb)]
      · exact hpaj z (by simp [hij])
      · exact ownCount_of_borrows hb
      · exfalso
        have hv : Lj.vars.contains z = true := by
          rcases Bool.eq_false_or_eq_true (Lj.vars.contains z) with h' | h'
          · exact h'
          · rw [ownCount_of_not_vars h'] at hn; omega
        rw [← hL0e] at hb
        rcases addBorrowsF_new ctx Lj z hb with h1 | h1 | ⟨-, h1, -⟩
        · exact hb' h1
        · exact hb' (hucj z (by simp [hij]) h1)
        · rw [hv] at h1; cases h1
      · exact ownCount_congr (by rw [hvv]) ⟨fun h => absurd h hb', fun h => absurd h hb⟩
    · obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.1 hj
      obtain ⟨i', hi', -, -, hkind, -⟩ := hsub z ij hij
      rw [hz] at hi'
      cases hi'
      have hkj : ij.kind = .token := by grind
      rw [ownCount_congr (L' := Lj) (by rw [hL0v]) ⟨
        fun hb => absurd hk (hL0.noToken z i hb hz),
        fun hb => absurd hkj (hjlok.noToken z ij hb hij)
      ⟩]

end Lean.Compiler.LCNF.ExplicitRcModel
