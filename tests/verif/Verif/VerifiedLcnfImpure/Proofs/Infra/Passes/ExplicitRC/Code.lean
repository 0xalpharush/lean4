module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Dead
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jmp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.InsLive
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Dead
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The output of `explicitRc` on a function body is RC-typed. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

/-- Only variables of `P` have derived values. -/
def DInv (P : FVarId → Prop) (ctx : Context) : Prop :=
  ∀ p c, c ∈ childrenOf ctx.derivedValMap p → P p

theorem CtxInv.ofJpCtx
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K) (j : FVarId) (Lj : LiveVars)
    : CtxInv R (jpCtx ctx j Lj) K :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩

theorem DInv.letCtx
    {P R : FVarId → Prop} {ctx ctx' : Context} {K : KCtx} {x : FVarId} {ty : Expr}
    {v : LetValue .impure} (hD : DInv P ctx) (h : CtxInv R ctx K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hP : ∀ y, LetValue.ReadsFrom v y → P y)
    : DInv P ctx' := by
  intro p c hc
  have h' := hf.1
  by_cases hpx : p = x
  · subst hpx
    exfalso
    obtain ⟨-, hpc, -⟩ := h'.dm_child p c hc
    by_cases hcx : c = p
    · subst hcx
      have := hf.2.1 (parentsOf_key hpc)
      have hm : c ∈ (parentsOf ctx'.derivedValMap c).toList := by simpa using hpc
      rw [this] at hm
      obtain ⟨-, hm⟩ := List.mem_filter.1 hm
      rw [hx] at hm
      cases hm
    · rw [hf.2.2.1 c hcx] at hpc
      obtain ⟨i, hi, -⟩ := h.key_of_parent hpc
      rw [hx] at hi
      cases hi
  · rcases hf.2.2.2.1 p hpx c hc with hc | rfl
    · exact hD p c hc
    · obtain ⟨-, hpc, -⟩ := h'.dm_child p c hc
      have := hf.2.1 (parentsOf_key hpc)
      have hm : p ∈ (parentsOf ctx'.derivedValMap c).toList := by simpa using hpc
      rw [this] at hm
      obtain ⟨hm, -⟩ := List.mem_filter.1 hm
      refine hP p (LetValue.readsFrom_iff.2 (.inl ⟨_, ?_, hm⟩))
      cases hd : LetValue.derivedArgs? v with
      | none => rw [hd] at hm; simp at hm
      | some ys => rw [hd] at hm; rfl

theorem alts_resetTarget_mem {y : FVarId}
    : ∀ {alts : List (Alt .impure)} {a : Alt .impure},
      a ∈ alts → Code.ResetTarget a.getCode y → Alts.ResetTarget alts y
  | b :: alts, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a <;> exact .inl h
    · cases b <;> exact .inr (alts_resetTarget_mem ha' h)

theorem alts_hasLet_mem {p : LetValue .impure → Prop}
    : ∀ {alts : List (Alt .impure)} {a : Alt .impure},
      a ∈ alts → Code.HasLet p a.getCode → Alts.HasLet p alts
  | b :: alts, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a <;> exact .inl h
    · cases b <;> exact .inr (alts_hasLet_mem ha' h)

theorem treeMap_get!_congr
    {α : Type} [Inhabited α]
    {t t' : FVarIdMap.Tree α} {y : FVarId} (h : Std.TreeMap.get? t' y = Std.TreeMap.get? t y)
    : Std.TreeMap.get! t' y = Std.TreeMap.get! t y := by
  simp only [Std.TreeMap.get!_eq_getElem!, Std.TreeMap.getElem!_eq_get!_getElem?,
    ← Std.TreeMap.get?_eq_getElem?, h]

theorem InfoOk.ofLetCtx
    {ctx : Context} {K : KCtx} (h : InfoOk ctx K)
    {decl : LetDecl .impure} (hx : K decl.fvarId = none)
    : InfoOk (letCtx ctx decl) K := fun y i hy => by
  have h' := FVarIdMap.get?_insert ctx.varMap decl.fvarId y (letVI ctx decl)
  simp only [ne_of_some hx hy, ite_false] at h'
  have : (letCtx ctx decl).varMap.get! y = ctx.varMap.get! y := by
    rw [letCtx_eq, Context.addDerivedLetDecl_varMap]
    exact treeMap_get!_congr h'
  rw [this]
  exact h y i hy

theorem ctxOf_nonPtr
    {K : KCtx} {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId} {y : FVarId}
    (h : K.NonPtr y)
    : (ctxOf K X B n pa).NonPtr y := by
  obtain ⟨i, hi, hk, hob, hig⟩ := h
  exact ⟨⟨.nonref, i.ty, i.ctor?⟩, by simp [ctxOf, hi, hk], rfl, hob, hig⟩

theorem deadEnd_borrowedValue
    {S : Sigs} {sp : Name → Array (Param .impure)} (hS : SigOk S sp)
    {Γ : RcCtx} {L : LiveVars} {x : FVarId} {f : Name} {as : Array (Arg .impure)} {h}
    (hd : LetValue.DeadEnd S Γ (.fap f as h))
    : LetValue.DeadEnd S Γ (borrowedValue L x (.fap f as h)) := by
  rcases borrowedValue_fap L x f as h with ⟨-, he⟩ | ⟨-, -, fB, hm, he⟩ <;> rw [he]
  · exact hd
  obtain ⟨ps, i, p, a, hps, hp, hpt, ha, hn⟩ := hd
  obtain ⟨psB, hpsB, hmap⟩ := hS.borrowed f fB hm ps hps
  have hi := congrArg (·[i]?) hmap
  simp only [List.getElem?_map, Array.getElem?_toList, hp, Option.map_some] at hi
  obtain ⟨pB, hpB, hpBe⟩ := Option.map_eq_some_iff.1 hi
  simp only [Prod.mk.injEq] at hpBe
  exact ⟨psB, i, pB, a, hpsB, hpB, hpBe.2.trans hpt, ha, hn⟩

/--
A `let` that fails at runtime: the structural induction gives the facts about the live
variables, and the output is the `let`, after increments of the arguments of a call.
-/
theorem let_dead_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (hS : SigOk S sp) (h : CtxInv R ctx K) (hK : KOk K)
    (hJ : JInv ctx K E JK J jpp) (hJL : JLOf ctx JK)
    {decl : LetDecl .impure} {k : Code .impure}
    (hpre : Code.RcPre S R retTy JK K E (.let decl k)) (hde : LetValue.DeadEnd S K.toRc decl.value)
    : CodeOk S retTy ctx K E JK J (.let decl k) (codeF sp jpp ctx (.let decl k)).1
      (codeF sp jpp ctx (.let decl k)).2 := by
  obtain ⟨hdl, hdj⟩ := codeF_dead sp jpp h (.let decl k) ctx hpre (DeadInv.ofCtxInv h hJ)
  refine ⟨codeF_live sp jpp _ _ hpre hJL, LOk.ofDead h hK hdl, hdj, ?_⟩
  have hx : K decl.fvarId = none := hpre.1
  have hv := hpre.2.1
  have hinfo := h.infoOk.ofLetCtx (decl := decl) hx
  rw [codeF]
  dsimp only
  obtain ⟨x, bn, ty, v⟩ := decl
  generalize codeF sp jpp (letCtx ctx ⟨x, bn, ty, v⟩) k = r
  obtain ⟨k', Lk⟩ := r
  generalize letCtx ctx ⟨x, bn, ty, v⟩ = ctx' at hinfo ⊢
  cases v with
  | oproj i y hh => exact .deadEnd (ctxOf_nonPtr (KCtx.toRc_nonPtr.1 hde))
  | reset n y hh => exact .deadEnd (ctxOf_nonPtr (KCtx.toRc_nonPtr.1 hde))
  | fap f as hh =>
    have hne : as ≠ #[] := by
      obtain ⟨_, _, _, _, _, _, _, ha, -⟩ := hde
      rintro rfl
      simp at ha
    have hlive := args_live hv hne
    simp only [letCodeF, letLiveF, useLetValueF]
    refine rc_incs hinfo hK (fun y hy hp => ?_) (.deadEnd ?_)
    · obtain ⟨i, hi, hnt⟩ := hlive y hy
      have hyx := ne_of_some hx hi
      refine ⟨i, hi, hnt, fun _ => ?_, .inl (hK.possRef y i hi ((hinfo y i hi).possRef.1 hp))⟩
      by_cases hb : ((useArgsF ctx' as Lk).erase x).borrows.contains y = true
      · exact .inl hb
      · refine .inr ?_
        rw [ownCount_eq (by rw [erase_vars, useArgsF_vars]; exact ⟨hyx, .inl hy⟩)
          (by simpa using hb)]
        omega
    · exact (deadEnd_borrowedValue hS hde).mono fun _ hy => ctxOf_nonPtr (KCtx.toRc_nonPtr.1 hy)
  | _ => first | exact hv.elim | simp [LetValue.DeadEnd] at hde

theorem codeF_typed
    {S : Sigs} {R P : FVarId → Prop} {retTy : Expr} {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {lctx : LCtx}
    (hS : SigOk S sp) (hjpp : ∀ j d, (lctx.funDecls .impure)[j]? = some d → jpp j = d.params)
    (c : Code .impure) (ctx : Context) (K : KCtx) (E : FVarId → Prop) (JK : JPreCtx) (J : RcJCtx)
    (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp) (hJL : JLOf ctx JK)
    (hE : EInv ctx K E) (hD : DInv P ctx) (hR : ∀ y, Code.ResetTarget c y → R y)
    (hP : ∀ y, Code.HasLet (fun v => LetValue.ReadsFrom v y) c → P y)
    (hA : ∀ f, Code.HasLet (fun v => ∃ as, v = .fvar f as) c → ¬ P f) (hjps : Code.JpsInLCtx lctx c)
    (hpre : Code.RcPre S R retTy JK K E c)
    : CodeOk S retTy ctx K E JK J c (codeF sp jpp ctx c).1 (codeF sp jpp ctx c).2 := by
  match c with
  | .let decl k =>
    by_cases hde : LetValue.DeadEnd S K.toRc decl.value
    · exact let_dead_ok hS h hK hJ hJL hpre hde
    have hx : K decl.fvarId = none := hpre.1
    have hf := CtxInv.letCtx (decl := decl) h hK hx hpre.2.1 hS.builtins hde
    refine let_ok hS h hK hJ hE hR
      (fun f as hv => List.eq_nil_iff_forall_not_mem.2 fun c' hc => ?_)
      hpre hde
      (codeF_typed hS hjpp k _ _ _ JK J hf.1 (hK.bindLet hpre.2.1) (hJ.letCtx hx hf)
        (by rw [JLOf, jlOf_eq (letCtx_jp ctx decl)]; exact hJL) (hE.letCtx h hx hf)
        (hD.letCtx h hx hf fun y hy => hP y (.inl hy))
        (fun y hy => hR y (.inr hy))
        (fun y hy => hP y (.inr hy))
        (fun f hf' => hA f (.inr hf'))
        hjps.2 hpre.2.2.2.2)
    exact hA f (.inl ⟨as, hv⟩) ((hD.letCtx h hx hf fun y hy => hP y (.inl hy)) f c' hc)
  | .jp ⟨j, bn, ps, ty, b⟩ k =>
    have hpre' := hpre
    obtain ⟨hjn, hfr, hnd, hjt, hpb, hpk⟩ := hpre'
    have hfr' : ∀ p ∈ ps.toList, K p.fvarId = none := hfr
    obtain ⟨⟨fd, hfd, hfdp⟩, hjb, hjk⟩ := hjps
    have hjpp' : jpp j = ps := (hjpp j fd hfd).trans hfdp
    have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
      unfold paramsCtx; rw [← Array.foldl_toList]
    have hbp := CtxInv.bindParams (R := R) ps.toList ctx K hnd hfr' h hK
    rw [← hpc] at hbp
    obtain ⟨hb', hpf, hKb⟩ := hbp
    have ihb :=
      codeF_typed hS hjpp b (paramsCtx ctx ps) (K.bindParams ps.toList)
        (fun _ => False)
        JK J hb' hKb (hJ.params h hK hnd hfr')
        (by rw [JLOf, jlOf_eq (paramsCtx_jp ctx ps)]; exact hJL)
        (fun _ h => h.elim)
        (fun p c hc => hD p c ((hpf.children p c).1 hc))
        (fun y hy => hR y (.inl hy))
        (fun y hy => hP y (.inl hy))
        (fun f hf => hA f (.inl hf))
        hjb hpb
    have hbf := bodyFacts h hnd hfr' ihb.lok hK
    have hLj
        : (addDecForDeadParamsF (paramsCtx ctx ps) ps (codeF sp jpp (paramsCtx ctx ps) b).1
            (codeF sp jpp (paramsCtx ctx ps) b).2).2
          = eraseAll (codeF sp jpp (paramsCtx ctx ps) b).2 ps.toList := by
      rw [addDecForDeadParamsF_eq, deadSteps_snd]
    rw [← hLj] at hbf
    have hlive
        : ∀ x,
          (addDecForDeadParamsF (paramsCtx ctx ps) ps (codeF sp jpp (paramsCtx ctx ps) b).1
                (codeF sp jpp (paramsCtx ctx ps) b).2).2.vars.contains x
              = true
            ↔ (jpPre JK ps b).live x := by
      intro x
      rw [hLj, eraseAll_vars, ihb.live]
      rfl
    have ihk :=
      codeF_typed hS hjpp k (jpCtx ctx j _) K
        (fun _ => False)
        (JK.set j (jpPre JK ps b)) _ (h.ofJpCtx j _) hK (hJ.insertJp hK hjn hjpp' hbf hlive)
        (by rw [hLj]; exact hJL.jp j ps b ihb.live)
        (fun _ h => h.elim)
        hD
        (fun y hy => hR y (.inr hy))
        (fun y hy => hP y (.inr hy))
        (fun f hf => hA f (.inr hf))
        hjk hpk
    exact jp_ok h hK hJ hpre ihb ihk
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ =>
    have hpre' := hpre
    obtain ⟨-, i, hd, hnt, -, halts⟩ := hpre'
    have hap := alts_rcPre_mem halts
    have hres
        : ∀ alt ∈ alts,
          AltStr sp jpp ctx K JK d alt ∧ AltOk S retTy sp jpp ctx K E JK J d alt := fun alt ha => by
      have hlt :=
        Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (a := alt)
          (Array.mem_toList_iff.1 ha)
      have hR' : ∀ y, Code.ResetTarget alt.getCode y → R y := fun y hy =>
        hR y (alts_resetTarget_mem ha hy)
      have hP' : ∀ y, Code.HasLet (fun v => LetValue.ReadsFrom v y) alt.getCode → P y := fun y hy =>
        hP y (alts_hasLet_mem ha hy)
      have hA' : ∀ f, Code.HasLet (fun v => ∃ as, v = .fvar f as) alt.getCode → ¬ P f := fun f hf =>
        hA f (alts_hasLet_mem ha hf)
      have hj' := Alts.all_iff.1 hjps.2 _ ha
      have hpa := hap alt ha
      match alt, hlt, hR', hP', hA', hj', hpa with
      | .ctorAlt c k hh, hlt, hR', hP', hA', hj', hpa =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        by_cases hx : i.Excludes c
        · obtain ⟨hdl, hdj⟩ :=
            codeF_dead sp jpp h k (ctorAltCtx ctx d c) hpa
              ((DeadInv.ofCtxInv h hJ).congr rfl rfl rfl fun _ => refine_isSome)
          exact ⟨
            ⟨
              codeF_live sp jpp k _ hpa hJL,
              LOk.ofDead h hK (hdl.congr rfl rfl fun _ => refine_isSome),
              hdj
            ⟩,
            fun hn => absurd hx (hn i hd)
          ⟩
        · have hok : AltOk S retTy sp jpp ctx K E JK J d (.ctorAlt c k hh) := fun _ =>
            codeF_typed hS hjpp k (ctorAltCtx ctx d c) (K.refine d c) E JK J
              (h.refine hd hnt (KInfo.nonref_of_not_excludes hx) (KInfo.shape_of_not_excludes hx))
              hK.refine (hJ.refine hd hnt) hJL hE.refine hD hR' hP' hA' hj' hpa
          exact ⟨hok.str hd hnt (fun _ _ _ he => by cases he; exact hx), hok⟩
      | .default k, hlt, hR', hP', hA', hj', hpa =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        have hok : AltOk S retTy sp jpp ctx K E JK J d (.default k) :=
          codeF_typed hS hjpp k ctx K E JK J h hK hJ hJL hE hD hR' hP' hA' hj' hpa
        exact ⟨hok.str hd hnt (fun _ _ _ he => by cases he), hok⟩
      | .alt .., _, _, _, _, _, hpa => exact hpa.elim
    exact cases_ok h hK hE hpre (fun alt ha => (hres alt ha).1) fun alt ha => (hres alt ha).2
  | .jmp j as =>
    exact jmp_ok h hK hJ hpre
  | .return x =>
    exact ret_ok h hK x hpre
  | .unreach ty =>
    exact unreach_ok h hK ty
  | .sset x i off y ty k hh =>
    exact sset_ok h hK hJ hE hpre
      (codeF_typed hS hjpp k ctx K E JK J h hK hJ hJL hE hD hR hP hA hjps.2 hpre.2.2.2.2.2)
  | .uset x i y k hh =>
    exact uset_ok h hK hJ hE hpre
      (codeF_typed hS hjpp k ctx K E JK J h hK hJ hJL hE hD hR hP hA hjps.2 hpre.2.2.2.2)
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. | .fun .. => exact hpre.elim
termination_by sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

end Lean.Compiler.LCNF.ExplicitRcModel
