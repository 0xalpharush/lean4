module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The `jp` case of the typing proof of `explicitRc`. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

section

variable {R : FVarId → Prop} {ctx : Context} {K : KCtx} {ps : Array (Param .impure)}

/--
The live variables of a join point body, as the pass records them, are those of the body without
its parameters.
-/
structure BodyFacts (ctx : Context) (K : KCtx) (Lj : LiveVars) : Prop where
  jl : JLOk K Lj ctx.derivedValMap
  borrowable
    : ∀ x,
      Lj.borrows.contains x = true
        → x ∈ ctx.unconditionalBorrows ∨ ∃ p, x ∈ childrenOf ctx.derivedValMap p
  uc : ∀ x, (K x).isSome → x ∈ ctx.unconditionalBorrows → Lj.borrows.contains x = true

theorem bodyFacts
    (h : CtxInv R ctx K) (hnd : (ps.toList.map (·.fvarId)).Nodup)
    (hfr : ∀ p ∈ ps.toList, K p.fvarId = none)
    {Lb : LiveVars} (hLb : LOk (paramsCtx ctx ps) (K.bindParams ps.toList) Lb)
    (hK : KOk K)
    : BodyFacts ctx K (eraseAll Lb ps.toList) := by
  have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
    unfold paramsCtx; rw [← Array.foldl_toList]
  obtain ⟨hb', hpf, -⟩ := CtxInv.bindParams ps.toList ctx K hnd hfr h hK
  rw [← hpc] at hb' hpf
  have hmem
      : ∀ z, (eraseAll Lb ps.toList).Mem z ↔ Lb.Mem z ∧ z ∉ ps.toList.map (·.fvarId) := fun z => by
    grind [LiveVars.Mem, eraseAll_vars, eraseAll_borrows]
  have hKb : ∀ z, z ∉ ps.toList.map (·.fvarId) → K.bindParams ps.toList z = K z := fun z hz =>
    KCtx.bindParams_not_mem hz
  have hnp : ∀ z, (K z).isSome → z ∉ ps.toList.map (·.fvarId) := fun z hz hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; rw [hfr p hp] at hz; cases hz
  refine ⟨
    ⟨
      fun z hz => ?_,
      fun z hz q hq => ?_,
      fun z i hz hu hp => ?_,
      fun z i hz hkz => ?_,
      fun z hz q hq => ?_
    ⟩,
    fun z hz => ?_,
    fun z hz hu => ?_
  ⟩
  · obtain ⟨hz, hnz⟩ := (hmem z).1 hz
    rw [← hKb z hnz]
    exact hLb.scope z hz
  · obtain ⟨hz, hnz⟩ := (eraseAll_borrows _ _ _).1 hz
    have hq' : q ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hq
    obtain ⟨iq, hiq, -⟩ := h.key_of_parent hq'
    exact (hmem q).2
      ⟨hLb.closed z hz q (by rw [hpf.parents z hnz]; exact hq'), hnp q (by simp [hiq])⟩
  · have hnz := hnp z (by simp [hz])
    exact (eraseAll_borrows _ _ _).2 ⟨hLb.unowned z i (by rw [hKb z hnz]; exact hz) hu hp, hnz⟩
  · obtain ⟨hz, hnz⟩ := (eraseAll_borrows _ _ _).1 hz
    exact hLb.noToken z i hz (by rw [hKb z hnz]; exact hkz)
  · have hq' : q ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hq
    exact h.key_of_parent hq'
  · obtain ⟨hz, hnz⟩ := (eraseAll_borrows _ _ _).1 hz
    rcases hLb.borrowable z hz with hu | ⟨p, hp⟩
    · rcases hpf.uc z hu with hu | ⟨q, hq, rfl, -⟩
      · exact .inl hu
      · exact absurd (List.mem_map_of_mem hq) hnz
    · exact .inr ⟨p, (hpf.children p z).1 hp⟩
  · exact (eraseAll_borrows _ _ _).2 ⟨hLb.uc z (hpf.uc_mono z hu), hnp z hz⟩

theorem JInv.params
    {E : FVarId → Prop} {JK : JPreCtx} {J : RcJCtx} {jpp : FVarId → Array (Param .impure)}
    (hJ : JInv ctx K E JK J jpp)
    (h : CtxInv R ctx K) (hK : KOk K) (hnd : (ps.toList.map (·.fvarId)).Nodup)
    (hfr : ∀ p ∈ ps.toList, K p.fvarId = none)
    : JInv (paramsCtx ctx ps) (K.bindParams ps.toList) (fun _ => False) JK J jpp := by
  have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
    unfold paramsCtx; rw [← Array.foldl_toList]
  obtain ⟨hb', hpf, -⟩ := CtxInv.bindParams ps.toList ctx K hnd hfr h hK
  rw [← hpc] at hb' hpf
  have hnp : ∀ z, (K z).isSome → z ∉ ps.toList.map (·.fvarId) := fun z hz hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; rw [hfr p hp] at hz; cases hz
  intro j
  have := hJ j
  split
  · rename_i hj; simp only [hj] at this; exact this
  · rename_i jp hj
    simp only [hj] at this
    obtain ⟨Kj, Lj, Dj, h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11⟩ := this
    have hKjK : ∀ z, (Kj z).isSome → (K z).isSome := fun z hz => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hz
      obtain ⟨i', hi', -⟩ := h6 z i hi
      simp [hi']
    refine ⟨
      Kj,
      Lj,
      Dj,
      by rw [hpf.jp]; exact h1,
      h2,
      h3,
      h4,
      h5,
      fun z i hz => ?_,
      h7,
      fun z hz => ?_,
      fun _ h => h.elim,
      fun z hz => ?_,
      fun z hz hu => ?_
    ⟩
    · obtain ⟨i', hi', hrest⟩ := h6 z i hz
      exact ⟨i', by rw [KCtx.bindParams_not_mem (hnp z (by simp [hi']))]; exact hi', hrest⟩
    · rw [h8 z hz]; simp only [paOf, hpf.parents z (hnp z (hKjK z hz))]
    · rcases h10 z hz with hu | ⟨p, hp⟩
      · exact .inl (hpf.uc_mono z hu)
      · exact .inr ⟨p, (hpf.children p z).2 hp⟩
    · rcases hpf.uc z hu with hu | ⟨q, hq, rfl, -⟩
      · exact h11 z hz hu
      · exact absurd (List.mem_map_of_mem hq) (hnp _ (hKjK _ hz))

def jpPre (JK : JPreCtx) (ps : Array (Param .impure)) (b : Code .impure) : JPre :=
  ⟨ps, fun x => Code.LiveIn JK.live b x ∧ x ∉ ps.toList.map (·.fvarId)⟩

noncomputable def jpInfo (K : KCtx) (ps : Array (Param .impure)) (Lj : LiveVars) (D : DerivedValMap)
    : JInfo :=
  ⟨ps, canon K (fun _ => False) Lj D, fun _ => []⟩

theorem JInv.insertJp
    {E : FVarId → Prop} {JK : JPreCtx} {J : RcJCtx} {jpp : FVarId → Array (Param .impure)}
    (hJ : JInv ctx K E JK J jpp)
    (hK : KOk K)
    {j : FVarId} {b : Code .impure} {Lj : LiveVars} (hj : JK j = none) (hjpp : jpp j = ps)
    (hbf : BodyFacts ctx K Lj) (hlive : ∀ x, Lj.vars.contains x = true ↔ (jpPre JK ps b).live x)
    : JInv { ctx with jpLiveVarMap := ctx.jpLiveVarMap.insert j Lj } K
      (fun _ => False)
      (JK.set j (jpPre JK ps b))
      (fun i => if i = j then some (jpInfo K ps Lj ctx.derivedValMap) else J i)
      jpp := by
  intro i
  by_cases hij : i = j
  · subst hij
    simp only [JPreCtx.set, ite_true]
    refine ⟨
      K,
      Lj,
      ctx.derivedValMap,
      by simp [FVarIdMap.get?_insert],
      rfl,
      hjpp,
      hlive,
      hK,
      fun z i hz => ⟨i, hz, rfl, Iff.rfl, .inl rfl, .inr rfl⟩,
      hbf.jl,
      fun _ _ => rfl,
      fun _ h => h.elim,
      hbf.borrowable,
      hbf.uc
    ⟩
  · have := hJ i
    simp only [JPreCtx.set, hij, ite_false]
    split
    · rename_i hi; simp only [hi] at this; exact this
    · rename_i jp hi
      simp only [hi] at this
      obtain ⟨Kj, Lj', Dj, h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11⟩ := this
      exact ⟨
        Kj,
        Lj',
        Dj,
        by simp [FVarIdMap.get?_insert, hij, h1],
        h2,
        h3,
        h4,
        h5,
        h6,
        h7,
        h8,
        fun _ h => h.elim,
        h10,
        h11
      ⟩

end

theorem LOk.congrCtx
    {ctx ctx' : Context} {K : KCtx} {L : LiveVars}
    (hL : LOk ctx' K L) (hD : ctx'.derivedValMap = ctx.derivedValMap)
    (huc : ctx'.unconditionalBorrows = ctx.unconditionalBorrows)
    : LOk ctx K L := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL
  rw [hD, huc] at *
  exact ⟨h1, h2, h3, h4, h5, h6⟩

def jpCtx (ctx : Context) (j : FVarId) (Lj : LiveVars) : Context := {
  ctx with
  jpLiveVarMap := ctx.jpLiveVarMap.insert j Lj
}

theorem jp_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp)
    {j : FVarId} {bn : Name} {ps : Array (Param .impure)} {ty : Expr} {b k : Code .impure}
    (hpre : Code.RcPre S R retTy JK K E (.jp ⟨j, bn, ps, ty, b⟩ k))
    (ihb : CodeOk S retTy (paramsCtx ctx ps) (K.bindParams ps.toList)
      (fun _ => False)
      JK J b (codeF sp jpp (paramsCtx ctx ps) b).1 (codeF sp jpp (paramsCtx ctx ps) b).2)
    (ihk : CodeOk S retTy
      (jpCtx ctx j
        (addDecForDeadParamsF (paramsCtx ctx ps) ps (codeF sp jpp (paramsCtx ctx ps) b).1
          (codeF sp jpp (paramsCtx ctx ps) b).2).2)
      K
      (fun _ => False)
      (JK.set j (jpPre JK ps b))
      (fun i =>
        if i = j then
          some (jpInfo K ps
            (addDecForDeadParamsF (paramsCtx ctx ps) ps (codeF sp jpp (paramsCtx ctx ps) b).1
              (codeF sp jpp (paramsCtx ctx ps) b).2).2
            ctx.derivedValMap)
        else
          J i)
      k
      (codeF sp jpp
        (jpCtx ctx j
          (addDecForDeadParamsF (paramsCtx ctx ps) ps (codeF sp jpp (paramsCtx ctx ps) b).1
            (codeF sp jpp (paramsCtx ctx ps) b).2).2)
        k).1
      (codeF sp jpp
        (jpCtx ctx j
          (addDecForDeadParamsF (paramsCtx ctx ps) ps (codeF sp jpp (paramsCtx ctx ps) b).1
            (codeF sp jpp (paramsCtx ctx ps) b).2).2)
        k).2)
    : CodeOk S retTy ctx K E JK J (.jp ⟨j, bn, ps, ty, b⟩ k)
      (codeF sp jpp ctx (.jp ⟨j, bn, ps, ty, b⟩ k)).1
      (codeF sp jpp ctx (.jp ⟨j, bn, ps, ty, b⟩ k)).2 := by
  obtain ⟨hjn, hfr, hnd, hjt, -, -⟩ := hpre
  have hfr' : ∀ p ∈ ps.toList, K p.fvarId = none := hfr
  rw [codeF]
  dsimp only [FunDecl.params, FunDecl.fvarId, FunDecl.value, FunDecl.type, FunDecl.binderName]
  generalize codeF sp jpp (paramsCtx ctx ps) b = rb at ihb ihk ⊢
  obtain ⟨b', Lb⟩ := rb
  dsimp only at ihb ihk ⊢
  have hbf := bodyFacts h hnd hfr' ihb.lok hK
  have hLj : (addDecForDeadParamsF (paramsCtx ctx ps) ps b' Lb).2 = eraseAll Lb ps.toList := by
    rw [addDecForDeadParamsF_eq, deadSteps_snd]
  rw [← hLj] at hbf
  generalize hLj' : (addDecForDeadParamsF (paramsCtx ctx ps) ps b' Lb).2 = Lj at hbf ihk hLj
  change CodeOk S retTy ctx K E JK J _ (Code.jp _ (codeF sp jpp (jpCtx ctx j Lj) k).1)
    (codeF sp jpp (jpCtx ctx j Lj) k).2
  generalize codeF sp jpp (jpCtx ctx j Lj) k = rk at ihk ⊢
  obtain ⟨k', Lk⟩ := rk
  dsimp only at ihk ⊢
  have hJset
      : (JK.set j (jpPre JK ps b)).live
        = fun j' y =>
          if j' = j then
            Code.LiveIn JK.live b y ∧ y ∉ ps.toList.map (·.fvarId)
          else
            JK.live j' y := by
    funext j' y
    simp only [JPreCtx.live, JPreCtx.set, jpPre]
    by_cases hj' : j' = j <;> simp [hj']
  have hLjk : ∀ z, Lj.Mem z → Lk.Mem z := fun z hz =>
    ihk.jumps j (jpPre JK ps b) Lj (by simp [JPreCtx.set]) (by simp [jpCtx, FVarIdMap.get?_insert])
      hjt z hz
  have hlok : LOk ctx K Lk := ihk.lok.congrCtx rfl rfl
  have hjpb : (paramsCtx ctx ps).jpLiveVarMap = ctx.jpLiveVarMap := by
    have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
      unfold paramsCtx; rw [← Array.foldl_toList]
    obtain ⟨-, hpf, -⟩ := CtxInv.bindParams ps.toList ctx K hnd hfr' h hK
    rw [hpc]
    exact hpf.jp
  refine ⟨fun z => ?_, hlok, fun j'' jp'' Lj'' hj'' hLj'' hjt'' z hz => ?_, ?_⟩
  · rw [ihk.live z, hJset]; rfl
  · have hj''j : j'' ≠ j := by rintro rfl; rw [hjn] at hj''; cases hj''
    rcases hjt'' with hjb | hjk
    · have hzK := hJ.scope hj'' hLj'' hz
      have hzb := ihb.jumps j'' jp'' Lj'' hj'' (by rw [hjpb]; exact hLj'') hjb z hz
      refine hLjk z ?_
      have hnz : z ∉ ps.toList.map (·.fvarId) := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; rw [hfr' p hp] at hzK; cases hzK
      rw [hLj]
      rcases hzb with hzb | hzb
      · exact .inl ((eraseAll_vars _ _ _).2 ⟨hzb, hnz⟩)
      · exact .inr ((eraseAll_borrows _ _ _).2 ⟨hzb, hnz⟩)
    · exact ihk.jumps j'' jp'' Lj'' (by simp [JPreCtx.set, hj''j, hj''])
        (by simp [jpCtx, FVarIdMap.get?_insert, hj''j, hLj'']) hjk z hz
  · have hJn : J j = none := by have := hJ j; simp only [hjn] at this; exact this
    have hcl : ∀ z, Lj.borrows.contains z = true → ∀ p ∈ parentsOf ctx.derivedValMap z, Lj.Mem p :=
      fun z hz p hp => hbf.jl.closed z hz p (by simpa [paOf] using hp)
    refine RcTyped.jp (jpInfo K ps Lj ctx.derivedValMap) hJn rfl
      (fun y hy => ?_)
      (fun y i i' hi hi' => by
        simp only [jpInfo, canon] at hi
        unfold canon at hi'
        rw [ctxOf_mode_token hi, ctxOf_mode_token hi'])
      (fun y i i' hi hi' => by
        simp only [jpInfo, canon] at hi
        unfold canon at hi'
        obtain ⟨k₁, h₁, -, e₁⟩ := ctxOf_ty hi
        obtain ⟨k₂, h₂, -, e₂⟩ := ctxOf_ty hi'
        rw [h₁] at h₂
        cases h₂
        exact .inr (e₁.trans e₂.symm))
      (canon_wf h hK hcl)
      (fun p hp =>
        ⟨by simp only [jpInfo, canon]; exact ctxOf_none (hfr' p hp), ctxOf_none (hfr' p hp)⟩)
      (fun _ _ _ q hq => by cases hq)
      ?_ ?_
    · obtain ⟨jy, hjy⟩ := Option.isSome_iff_exists.1 hy
      simp only [jpInfo, canon] at hjy
      obtain ⟨iy, hiy, -, -⟩ := ctxOf_ty hjy
      cases hk : iy.kind with
      | nonref => simp [canon, ctxOf_nonref hiy hk]
      | persistent => simp [canon, ctxOf_persistent hiy hk]
      | token =>
        rw [ctxOf_token hiy hk] at hjy
        split at hjy
        · rename_i hn
          have hv : Lj.vars.contains y = true := by grind [ownCount]
          rcases hLjk y (.inl hv) with hv' | hb
          · have hb' : Lk.borrows.contains y = false := by
              rcases Bool.eq_false_or_eq_true (Lk.borrows.contains y) with hb | hb
              · exact absurd hk (ihk.lok.noToken y iy hb hiy)
              · exact hb
            simp [canon, ctxOf_token hiy hk, ownCount_eq hv' hb']
          · exact absurd hk (ihk.lok.noToken y iy hb hiy)
        · cases hjy
      | obj =>
        have hm : Lj.Mem y := by
          by_cases hB : Lj.borrows.contains y = true
          · exact .inr hB
          · by_cases hn : 0 < ownCount Lj y
            · simp only [ownCount] at hn
              split at hn
              · rename_i hc; exact .inl hc.1
              · omega
            · rw [ctxOf_dead hiy hk hB (by omega)] at hjy; cases hjy
        obtain ⟨j', hj', -⟩ := canon_live (E := E) (ctx := ctx) hK hiy (by simp [hk]) (hLjk y hm)
        simp [hj']
    · have := body_typed h hK ps hnd hfr' ihb.lok ihb.typed
      rw [hLj'] at this
      exact this
    · refine RcTyped.weaken ?_ (canon_wf h hK hlok.closed) ihk.typed
      unfold canon
      exact ctxOf_dropsTo fun z i _ => DropCond.of_eq fun _ _ h => h.elim

end Lean.Compiler.LCNF.ExplicitRcModel
