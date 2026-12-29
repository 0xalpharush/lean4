module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Extend
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Binding parameters, for the bodies of join points and functions. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

def paramVI (ctx : Context) (p : Param .impure) : VarInfo where
  isPossibleRef := p.type.isPossibleRef
  isDefiniteRef := p.type.isDefiniteRef
  persistent := false
  idx := ctx.idx
  ctorInfo := none

theorem addDerivedValue_fields (ctx : Context) (ps : Array FVarId) (c : FVarId)
    : (ctx.addDerivedValue ps c).varMap = ctx.varMap
      ∧ (ctx.addDerivedValue ps c).unconditionalBorrows = ctx.unconditionalBorrows
      ∧ (ctx.addDerivedValue ps c).jpLiveVarMap = ctx.jpLiveVarMap
      ∧ (ctx.addDerivedValue ps c).resetTargets = ctx.resetTargets := by
  unfold Context.addDerivedValue; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- What binding a parameter does to the reader context, besides preserving `CtxInv`. -/
structure ParamFacts (ctx ctx' : Context) (p : Param .impure) : Prop where
  uc_mono' : p.borrow = true → p.type.isPossibleRef = true → p.fvarId ∈ ctx'.unconditionalBorrows
  uc
    : ∀ z,
      z ∈ ctx'.unconditionalBorrows
        → z ∈ ctx.unconditionalBorrows
          ∨ (z = p.fvarId ∧ p.borrow = true ∧ p.type.isPossibleRef = true)
  uc_mono : ∀ z, z ∈ ctx.unconditionalBorrows → z ∈ ctx'.unconditionalBorrows
  parents : ∀ z, z ≠ p.fvarId → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z
  parents_self : parentsOf ctx'.derivedValMap p.fvarId = #[]
  children : ∀ z y, y ∈ childrenOf ctx'.derivedValMap z ↔ y ∈ childrenOf ctx.derivedValMap z
  jp : ctx'.jpLiveVarMap = ctx.jpLiveVarMap
  reset : ctx'.resetTargets = ctx.resetTargets

theorem CtxInv.bindParam
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K) (hK : KOk K)
    {p : Param .impure} (hp : K p.fvarId = none)
    : CtxInv R (paramCtx ctx p) (K.bind p.fvarId p.type .obj none p.borrow)
      ∧ ParamFacts ctx (paramCtx ctx p) p := by
  have hxD := h.not_key hp
  let ctx₁ : Context := {
    ctx with
    idx := ctx.idx + 1
    varMap := ctx.varMap.insert p.fvarId (paramVI ctx p)
  }
  obtain ⟨hmem, hpx, hpz, hcx, hcz⟩ := addDerivedValue_derived ctx₁ #[] p.fvarId hxD (by simp)
  have hpc
      : paramCtx ctx p
        = if p.borrow && p.type.isPossibleRef then
            (ctx₁.addDerivedValue #[] p.fvarId).addUnconditionalBorrow p.fvarId
          else
            ctx₁.addDerivedValue #[] p.fvarId :=
    rfl
  have hD : (paramCtx ctx p).derivedValMap = (ctx₁.addDerivedValue #[] p.fvarId).derivedValMap := by
    rw [hpc]; split <;> rfl
  obtain ⟨hf1, hf2, hf3, hf4⟩ := addDerivedValue_fields ctx₁ #[] p.fvarId
  have huc
      : ∀ z,
        z ∈ (paramCtx ctx p).unconditionalBorrows
          ↔ z ∈ ctx.unconditionalBorrows
            ∨ (z = p.fvarId ∧ (p.borrow = true ∧ p.type.isPossibleRef = true)) := by
    intro z
    rw [hpc]
    split
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      simp only [Context.addUnconditionalBorrow, List.mem_cons, hf2]
      exact ⟨fun h => h.elim (fun h => .inr ⟨h, hb⟩) .inl, fun h => h.elim .inr (fun h => .inl h.1)⟩
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      rw [hf2]
      exact ⟨.inl, fun h => h.elim id (fun h => absurd h.2 hb)⟩
  have hctxD : ctx₁.derivedValMap = ctx.derivedValMap := rfl
  refine ⟨
    ?_,
    ⟨
      fun hb hp' => (huc _).2 (.inr ⟨rfl, hb, hp'⟩),
      fun z hz => (huc z).1 hz,
      fun z hz => (huc z).2 (.inl hz),
      fun z hz => by rw [hD, hpz z hz],
      by rw [hD, hpx],
      fun z y => ?_,
      ?_,
      ?_
    ⟩
  ⟩
  · refine CtxInv.extend (ctx' := paramCtx ctx p) (hasEntry := True)
      (isRoot := p.borrow = true ∧ p.type.isPossibleRef = true) (qs := #[]) (vi := paramVI ctx p) h
      hK hp ?_ ?_ huc ?_ ?_ ?_ ?_ ?_ (by simp)
      (fun _ => by split <;> simp)
      (by simp)
      (fun hr => ⟨hr.1, rfl, fun _ => trivial⟩)
      (fun _ hu => .inl ⟨hu, ‹_›⟩)
      (fun hp' => by split at hp' <;> cases hp')
      ?_
    · rw [hpc]; split <;> simp only [Context.addUnconditionalBorrow, hf4] <;> rfl
    · intro z
      rw [hpc]
      split <;> simp only [Context.addUnconditionalBorrow, hf1] <;> exact varMap_get?_insert _ _ _ _
    · intro z; rw [hD, hmem, hctxD]; simp
    · rw [hD]; exact hpx
    · intro z hz; rw [hD]; exact hpz z hz
    · rw [hD]; exact hcx
    · intro z hz y; rw [hD, hcz z hz y, hctxD]; simp
    · refine ⟨
        ?_,
        fun hd => .inl (isDefiniteRef_object hd),
        fun hn => ?_,
        fun h' => (by cases h'),
        fun c hc => (by cases hc),
        fun ht => ?_
      ⟩
      · simp only [paramVI]; cases hpr : p.type.isPossibleRef <;> simp
      · simp only [paramVI]
        cases hd : p.type.isDefiniteRef
        · rfl
        · have := isPossibleRef_of_def hd; simp_all
      · simp only at ht; split at ht <;> cases ht
  · by_cases hz : z = p.fvarId
    · subst hz
      rw [hD, hcx]
      simp only [List.not_mem_nil, false_iff]
      intro hy
      rw [childrenOf_eq,
          show ctx.derivedValMap.get? p.fvarId = none from
            Option.not_isSome_iff_eq_none.1 (fun h' => hxD ((dm_mem_iff _ _).2 h'))]
        at hy
      simp at hy
    · rw [hD, hcz z hz y, hctxD]; simp
  · rw [hpc]; split <;> simp only [Context.addUnconditionalBorrow, hf3] <;> rfl
  · rw [hpc]; split <;> simp only [Context.addUnconditionalBorrow, hf4] <;> rfl

theorem KOk.bindParam {K : KCtx} (hK : KOk K) (x : FVarId) (ty : Expr) (u : Prop)
    : KOk (K.bind x ty .obj none u) where
  possRef z i hz hk := by
    by_cases hzx : z = x
    · grind [KCtx.bind_self]
    · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz; exact hK.possRef z i hz hk
  token z i hz hk := by
    by_cases hzx : z = x
    · subst hzx; rw [KCtx.bind_self] at hz; cases hz; simp only at hk; split at hk <;> cases hk
    · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz; exact hK.token z i hz hk
  unowned z i hz hu := by
    by_cases hzx : z = x
    · subst hzx; rw [KCtx.bind_self] at hz; cases hz; simp only; split <;> simp
    · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz; exact hK.unowned z i hz hu

structure ParamsFacts (ctx ctx' : Context) (ps : List (Param .impure)) : Prop where
  uc
    : ∀ z,
      z ∈ ctx'.unconditionalBorrows
        → z ∈ ctx.unconditionalBorrows
          ∨ ∃ q ∈ ps, q.fvarId = z ∧ q.borrow = true ∧ q.type.isPossibleRef = true
  uc_mono : ∀ z, z ∈ ctx.unconditionalBorrows → z ∈ ctx'.unconditionalBorrows
  uc_ps
    : ∀ q ∈ ps, q.borrow = true → q.type.isPossibleRef = true → q.fvarId ∈ ctx'.unconditionalBorrows
  parents
    : ∀ z, z ∉ ps.map (·.fvarId) → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z
  parents_ps : ∀ z, z ∈ ps.map (·.fvarId) → parentsOf ctx'.derivedValMap z = #[]
  children : ∀ z y, y ∈ childrenOf ctx'.derivedValMap z ↔ y ∈ childrenOf ctx.derivedValMap z
  jp : ctx'.jpLiveVarMap = ctx.jpLiveVarMap
  reset : ctx'.resetTargets = ctx.resetTargets

theorem CtxInv.bindParams {R : FVarId → Prop}
    : ∀ (ps : List (Param .impure)) (ctx : Context) (K : KCtx),
      (ps.map (·.fvarId)).Nodup → (∀ p ∈ ps, K p.fvarId = none) → CtxInv R ctx K → KOk K
        → CtxInv R (ps.foldl ExplicitRcModel.paramCtx ctx) (K.bindParams ps)
          ∧ ParamsFacts ctx (ps.foldl ExplicitRcModel.paramCtx ctx) ps ∧ KOk (K.bindParams ps)
  | [], ctx, K, _, _, h, hK => ⟨
    h,
    ⟨
      fun z hz => .inl hz,
      fun _ h => h,
      fun _ h => by simp at h,
      fun _ _ => rfl,
      fun _ h => by simp at h,
      fun _ _ => Iff.rfl,
      rfl,
      rfl
    ⟩,
    hK
  ⟩
  | p :: ps, ctx, K, hnd, hps, h, hK => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨h1, hf1⟩ := h.bindParam hK (hps p (.head _))
    have hps'
        : ∀ q ∈ ps, K.bind p.fvarId p.type .obj none p.borrow q.fvarId = none := fun q hq => by
      grind [KCtx.bind_ne]
    obtain ⟨h2, hf2, hK2⟩ := CtxInv.bindParams ps _ _ hnd.2 hps' h1 (hK.bindParam _ _ _)
    rw [List.foldl_cons, KCtx.bindParams]
    refine ⟨
      h2,
      ⟨
        fun z hz => ?_,
        fun z hz => hf2.uc_mono z (hf1.uc_mono z hz),
        fun q hq hb hp => ?_,
        fun z hz => ?_,
        fun z hz => ?_,
        fun z y => (hf2.children z y).trans (hf1.children z y),
        hf2.jp.trans hf1.jp,
        hf2.reset.trans hf1.reset
      ⟩,
      hK2
    ⟩
    · rcases hf2.uc z hz with hz | ⟨q, hq, hqz⟩
      · rcases hf1.uc z hz with hz | ⟨rfl, hb, hp⟩
        · exact .inl hz
        · exact .inr ⟨p, .head _, rfl, hb, hp⟩
      · exact .inr ⟨q, .tail _ hq, hqz⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hf2.uc_mono _ (hf1.uc_mono' hb hp)
      · exact hf2.uc_ps q hq hb hp
    · simp only [List.map_cons, List.mem_cons, not_or] at hz
      rw [hf2.parents z hz.2, hf1.parents z hz.1]
    · simp only [List.map_cons, List.mem_cons] at hz
      by_cases hz' : z ∈ ps.map (·.fvarId)
      · exact hf2.parents_ps z hz'
      · rcases hz with rfl | hz
        · rw [hf2.parents _ hz', hf1.parents_self]
        · exact absurd hz hz'

/-! ## Decrements of dead parameters -/

def deadStep (ctx : Context) (r : Code .impure × LiveVars) (p : Param .impure)
    : Code .impure × LiveVars :=
  (addDecIfNeededF ctx r.2 p.fvarId r.1, r.2.erase p.fvarId)

theorem addDecForDeadParamsF_eq
    (ctx : Context) (ps : Array (Param .impure)) (k : Code .impure) (L : LiveVars)
    : addDecForDeadParamsF ctx ps k L = ps.toList.foldl (deadStep ctx) (k, L) := by
  unfold addDecForDeadParamsF
  rw [← Array.foldl_toList]
  rfl

def eraseAll (L : LiveVars) (l : List (Param .impure)) : LiveVars :=
  l.foldl (fun L p => L.erase p.fvarId) L

def addVars (L : LiveVars) (l : List (Param .impure)) : LiveVars :=
  l.foldl (fun L p => L.addVar p.fvarId) L

theorem deadSteps_snd (ctx : Context)
    : ∀ (l : List (Param .impure)) (k : Code .impure) (L : LiveVars),
      (l.foldl (deadStep ctx) (k, L)).2 = eraseAll L l
  | [], _, _ => rfl
  | _p :: l, _k, _L => deadSteps_snd ctx l _ _

theorem eraseAll_vars
    : ∀ (l : List (Param .impure)) (L : LiveVars) (z : FVarId),
      (eraseAll L l).vars.contains z = true ↔ L.vars.contains z = true ∧ z ∉ l.map (·.fvarId)
  | [], L, z => by simp [eraseAll]
  | p :: l, L, z => by
    simp only [eraseAll, List.foldl_cons] at *
    rw [show List.foldl (fun L p => L.erase p.fvarId) (L.erase p.fvarId) l
          = eraseAll (L.erase p.fvarId) l from
        rfl,
      eraseAll_vars l, erase_vars]
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem eraseAll_borrows
    : ∀ (l : List (Param .impure)) (L : LiveVars) (z : FVarId),
      (eraseAll L l).borrows.contains z = true ↔ L.borrows.contains z = true ∧ z ∉ l.map (·.fvarId)
  | [], L, z => by simp [eraseAll]
  | p :: l, L, z => by
    simp only [eraseAll, List.foldl_cons] at *
    rw [show List.foldl (fun L p => L.erase p.fvarId) (L.erase p.fvarId) l
          = eraseAll (L.erase p.fvarId) l from
        rfl,
      eraseAll_borrows l, erase_borrows]
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem addVars_vars
    : ∀ (l : List (Param .impure)) (L : LiveVars) (z : FVarId),
      (addVars L l).vars.contains z = true ↔ L.vars.contains z = true ∨ z ∈ l.map (·.fvarId)
  | [], L, z => by simp [addVars]
  | p :: l, L, z => by
    simp only [addVars, List.foldl_cons] at *
    rw [show List.foldl (fun L p => L.addVar p.fvarId) (L.addVar p.fvarId) l
          = addVars (L.addVar p.fvarId) l from
        rfl,
      addVars_vars l, addVar_vars]
    simp only [List.map_cons, List.mem_cons, Bool.or_eq_true, beq_iff_eq]
    exact ⟨
      fun h => by rcases h with (h | h) | h <;> simp_all,
      fun h => by rcases h with h | h | h <;> simp_all
    ⟩

theorem addVars_borrows
    : ∀ (l : List (Param .impure)) (L : LiveVars), (addVars L l).borrows = L.borrows
  | [], _ => rfl
  | p :: l, L => (addVars_borrows l (L.addVar p.fvarId)).trans (addVar_borrows L p.fvarId)

theorem addDecIfNeededF_congr
    {ctx : Context} {L L' : LiveVars} {x : FVarId} (hv : L.vars.contains x = L'.vars.contains x)
    (hb : L.borrows.contains x = L'.borrows.contains x)
    (k : Code .impure)
    : addDecIfNeededF ctx L x k = addDecIfNeededF ctx L' x k := by
  simp only [addDecIfNeededF, hv, hb]

theorem deadSteps_typed
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {J : RcJCtx} {ctx : Context} {K : KCtx}
    (h : CtxInv R ctx K) (hK : KOk K)
    {E : FVarId → Prop}
    : ∀ (l : List (Param .impure)) (k : Code .impure) (L₀ Lc : LiveVars),
      (l.map (·.fvarId)).Nodup
        → (∀ p ∈ l,
          Lc.vars.contains p.fvarId = L₀.vars.contains p.fvarId
            ∧ Lc.borrows.contains p.fvarId = L₀.borrows.contains p.fvarId)
        → (∀ p ∈ l, (K p.fvarId).isSome)
        → (∀ z, L₀.borrows.contains z = true → ∀ q ∈ parentsOf ctx.derivedValMap z, L₀.Mem q)
        → (∀ z ∈ ctx.unconditionalBorrows, L₀.borrows.contains z = true)
        → RcTyped S retTy J (canon K E L₀ ctx.derivedValMap) k
        → RcTyped S retTy J (canon K E (addVars L₀ l) ctx.derivedValMap)
          (l.foldl (deadStep ctx) (k, Lc)).1
  | [], _, _, _, _, _, _, _, _, hk => hk
  | p :: l, k, L₀, Lc, hnd, hc, hs, hcl, huc, hk => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (hs p (.head _))
    have h1 := rc_decIfNeeded h hK hcl huc h.pers hi hk
    rw [← addDecIfNeededF_congr (hc p (.head _)).1 (hc p (.head _)).2] at h1
    refine deadSteps_typed h hK l _ (L₀.addVar p.fvarId) _ hnd.2
      (fun q hq => ?_)
      (fun q hq => hs q (.tail _ hq))
      (fun z hz q hq => mem_addVar _ (hcl z (by rwa [addVar_borrows] at hz) q hq))
      (fun z hz => by rw [addVar_borrows]; exact huc z hz)
      h1
    have hqp : q.fvarId ≠ p.fvarId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hq)
    obtain ⟨h1, h2⟩ := hc q (.tail _ hq)
    have hb : (p.fvarId == q.fvarId) = false := by simp [Ne.symm hqp]
    refine ⟨?_, ?_⟩
    · simp only [LiveVars.erase, Std.HashSet.contains_erase, addVar_vars, h1, hb]; simp
    · simp only [LiveVars.erase, Std.HashSet.contains_erase, addVar_borrows, h2, hb]; simp

/-! ## The body of a join point or function -/

theorem bindParams_ctxOf {B' : FVarId → Prop} {n' : FVarId → Nat} {pa' : FVarId → List FVarId}
    : ∀ (l : List (Param .impure)) (K' : KCtx) (B : FVarId → Prop) (n : FVarId → Nat)
        (pa : FVarId → List FVarId),
      (l.map (·.fvarId)).Nodup → (∀ p ∈ l, K' p.fvarId = none)
        → (∀ z, z ∉ l.map (·.fvarId) → (B z ↔ B' z) ∧ n z = n' z ∧ pa z = pa' z)
        → (∀ p ∈ l,
          p.type.isPossibleRef = true
            → ModeMatch (if p.borrow then .obj 0 false (some []) else .obj 1 false none) .obj False
              (B' p.fvarId) (n' p.fvarId) (pa' p.fvarId))
        → (ctxOf K' (fun _ => False) B n pa).bindParams (fun _ => []) l
          = ctxOf (K'.bindParams l) (fun _ => False) B' n' pa'
  | [], K', B, n, pa, _, _, hoff, _ => by
    simp only [RcCtx.bindParams, KCtx.bindParams]
    refine ctxOf_congr fun z i _ => ?_
    obtain ⟨h1, h2, h3⟩ := hoff z (by simp)
    exact ⟨fun _ => ⟨h1, h2, fun _ => h3, fun _ _ => Iff.rfl⟩, fun _ => h2⟩
  | p :: l, K', B, n, pa, hnd, hfr, hoff, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [RcCtx.bindParams, KCtx.bindParams]
    rw [ctxOf_bind
      (X' := fun _ => False)
      (B' := upd B p.fvarId (B' p.fvarId)) (n' := upd n p.fvarId (n' p.fvarId))
      (pa' := upd pa p.fvarId (pa' p.fvarId)) (kind := .obj) (c := none) (u := p.borrow = true)
      (hfr p (.head _)) (by simpa [upd] using hm p (.head _))
      (fun z hz => by simp [upd_ne _ _ hz])]
    refine bindParams_ctxOf l _ _ _ _ hnd.2
      (fun q hq => ?_)
      (fun z hz => ?_)
      (fun q hq => hm q (.tail _ hq))
    · have hqp : q.fvarId ≠ p.fvarId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hq)
      rw [KCtx.bind_ne _ _ _ _ _ hqp]
      exact hfr q (.tail _ hq)
    · by_cases hzp : z = p.fvarId
      · subst hzp; simp [upd]
      · simp only [upd_ne _ _ hzp]
        exact hoff z (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hzp, hz⟩)

theorem bindParams_isSome
    : ∀ (l : List (Param .impure)) (K : KCtx) (z : FVarId),
      (K z).isSome ∨ z ∈ l.map (·.fvarId) → (K.bindParams l z).isSome
  | [], K, z, h => by simpa [KCtx.bindParams] using h
  | p :: l, K, z, h => by
    rw [KCtx.bindParams]
    refine bindParams_isSome l _ z ?_
    simp only [List.map_cons, List.mem_cons] at h
    by_cases hz : z = p.fvarId
    · subst hz; left; simp [KCtx.bind_self]
    · grind [KCtx.bind_ne]

theorem body_typed
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {J : RcJCtx} {ctx : Context} {K : KCtx}
    (h : CtxInv R ctx K) (hK : KOk K)
    (ps : Array (Param .impure))
    (hnd : (ps.toList.map (·.fvarId)).Nodup) (hfr : ∀ p ∈ ps.toList, K p.fvarId = none)
    {Lb : LiveVars} {b' : Code .impure} (hLb : LOk (paramsCtx ctx ps) (K.bindParams ps.toList) Lb)
    (hb : RcTyped S retTy J
      (canon (K.bindParams ps.toList) (fun _ => False) Lb (paramsCtx ctx ps).derivedValMap) b')
    : RcTyped S retTy J
      ((canon K
        (fun _ => False)
        (addDecForDeadParamsF (paramsCtx ctx ps) ps b' Lb).2
        ctx.derivedValMap).bindParams (fun _ => []) ps.toList)
      (addDecForDeadParamsF (paramsCtx ctx ps) ps b' Lb).1 := by
  have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
    unfold paramsCtx; rw [← Array.foldl_toList]
  obtain ⟨hb', hpf, hKb⟩ := CtxInv.bindParams ps.toList ctx K hnd hfr h hK
  rw [← hpc] at hb' hpf
  rw [addDecForDeadParamsF_eq, deadSteps_snd]
  have hsome : ∀ p ∈ ps.toList, (K.bindParams ps.toList p.fvarId).isSome := by
    intro p hp
    exact bindParams_isSome _ _ _ (.inr (List.mem_map_of_mem hp))
  have ht :=
    deadSteps_typed hb' hKb ps.toList b' Lb Lb hnd
      (fun _ _ => ⟨rfl, rfl⟩)
      hsome hLb.closed hLb.uc hb
  unfold canon at ht ⊢
  rw [bindParams_ctxOf ps.toList K _ _ _ hnd hfr (fun z hz => ?_) (fun p hp hpr => ?_)]
  · exact ht
  · refine ⟨
      by rw [eraseAll_borrows, addVars_borrows]; exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩,
      ownCount_congr ?_
        (by rw [eraseAll_borrows, addVars_borrows]; exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩),
      ?_
    ⟩
    · rw [eraseAll_vars, addVars_vars]; exact ⟨fun h => .inl h.1, fun h => ⟨h.resolve_right hz, hz⟩⟩
    · simp only [paOf, hpf.parents z hz]
  · have hpm := List.mem_map_of_mem (f := (·.fvarId)) hp
    have hpa : paOf (paramsCtx ctx ps).derivedValMap p.fvarId = [] := by
      simp [paOf, hpf.parents_ps _ hpm]
    split
    · rename_i hbor
      have hb2 : (addVars Lb ps.toList).borrows.contains p.fvarId = true := by
        rw [addVars_borrows]; exact hLb.uc _ (hpf.uc_ps p hp hbor hpr)
      exact ⟨rfl, hb2, (ownCount_of_borrows hb2).symm, rfl, hpa⟩
    · rename_i hbor
      have hnb : Lb.borrows.contains p.fvarId = false := by
        rcases Bool.eq_false_or_eq_true (Lb.borrows.contains p.fvarId) with hb3 | hb3
        · exfalso
          rcases hLb.borrowable _ hb3 with hu | ⟨q, hq⟩
          · rcases hpf.uc _ hu with hu | ⟨q, hq, hqe, hqb, -⟩
            · obtain ⟨-, -, i, hi, -⟩ := h.uc _ hu; rw [hfr p hp] at hi; cases hi
            · rw [List.eq_of_nodup_map hnd hq hp hqe] at hqb; exact hbor hqb
          · have := (hb'.dm_child q _ hq).2.1
            rw [hpf.parents_ps _ hpm] at this
            simp at this
        · exact hb3
      refine ⟨rfl, by rw [addVars_borrows, hnb]; simp, by omega, ?_, by simp⟩
      exact ownCount_eq ((addVars_vars _ _ _).2 (.inr hpm)) (by rw [addVars_borrows, hnb])

end Lean.Compiler.LCNF.ExplicitRcModel
