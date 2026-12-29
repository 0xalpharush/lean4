module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CollectUsed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Attach
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Wp
import all Verif.VerifiedLcnfImpure.Base.Axioms

/-!
The pure projection pushing `PushProjSpec.Decl.pushProj` keeps the syntactic facts that the
well-formedness proof needs (`Preserves`).

`Code.pushProj_rel` relates the input and output of the pass in every relation with the closure
properties `PushClosed`, which the syntactic facts, the refinements of the Impure level and of the Heap
level, and the typing instantiate.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec.Refine

open Sem InternalizeSpec
open Sem.Impure

/-! ## Syntactic facts -/

/-- `c` has no instructions that only `insertResetReuse` and later passes introduce. -/
def Code.PreRC (c : Code .impure) : Prop := Code.NoRC c ∧ Code.LetValuesNoMemory c

/-- The syntactic invariants of `S` carry over to `T`. -/
structure Preserves (S T : Code .impure) : Prop where
  fv : ∀ y, Code.fv T y → Code.fv S y
  jfv : ∀ y, Code.jfv T y → Code.jfv S y
  sep : Code.KindsSep S → Code.KindsSep T
  follow : ∀ o, Code.SetsFollow o S → Code.SetsFollow o T
  sets : ∀ o r, Code.SetsFollow o S → Code.setsAfter r T = Code.setsAfter r S
  ctors : ∀ o, Code.SetsFollow o S → Code.CtorsCovered S → Code.CtorsCovered T
  stores : ∀ y, Code.Stores y T → Code.Stores y S
  refDiscr : ∀ y, Code.RefDiscr y T → Code.RefDiscr y S
  allH : ∀ H : Head → Prop, Code.AllH H S → Code.AllH H T

theorem Preserves.refl (c : Code .impure) : Preserves c c := ⟨
  fun _ => id,
  fun _ => id,
  id,
  fun _ => id,
  fun _ _ _ => rfl,
  fun _ _ => id,
  fun _ => id,
  fun _ => id,
  fun _ => id
⟩

theorem Preserves.trans {a b c : Code .impure} (h₁ : Preserves a b) (h₂ : Preserves b c)
    : Preserves a c := ⟨
  fun y h => h₁.fv y (h₂.fv y h),
  fun y h => h₁.jfv y (h₂.jfv y h),
  fun h => h₂.sep (h₁.sep h),
  fun o h => h₂.follow o (h₁.follow o h),
  fun o r h => (h₂.sets o r (h₁.follow o h)).trans (h₁.sets o r h),
  fun o hs h => h₂.ctors o (h₁.follow o hs) (h₁.ctors o hs h),
  fun y h => h₁.stores y (h₂.stores y h),
  fun y h => h₁.refDiscr y (h₂.refDiscr y h),
  fun H h => h₂.allH H (h₁.allH H h)
⟩

theorem Preserves.preRC {S T : Code .impure} (h : Preserves S T) (hp : Code.PreRC S)
    : Code.PreRC T :=
  ⟨h.allH _ hp.1, h.allH _ hp.2⟩

theorem Preserves.of_eq {a b : Code .impure} (h : a = b) : Preserves a b := h ▸ Preserves.refl a

theorem Preserves.attach (d : CodeDecl .impure) {T T' : Code .impure} (h : Preserves T T')
    : Preserves (attachCodeDecl d T) (attachCodeDecl d T') := by
  cases d with
  | «let» decl =>
    refine ⟨
      fun y hy => ?_,
      h.jfv,
      fun hs => ?_,
      fun o hs => h.follow _ hs,
      fun _ _ _ => rfl,
      fun o hs hc => ?_,
      h.stores,
      h.refDiscr,
      fun H hk => ⟨hk.1, h.allH H hk.2⟩
    ⟩
    · exact hy.imp_right (And.imp_right (h.fv y))
    · exact ⟨fun hj => hs.1 (h.jfv _ hj), h.sep hs.2⟩
    · simp only [attachCodeDecl] at hs hc ⊢
      rw [Code.ctorsCovered_let] at hc ⊢
      refine ⟨?_, h.ctors _ hs hc.2⟩
      have he := h.sets _ decl.fvarId hs
      have h0 := hc.1
      revert h0
      generalize decl.value = v
      cases v <;> first | (intro h0; exact ObjSetsCover.congr he h0) | (intro; trivial)
  | jp decl =>
    simp only [attachCodeDecl]
    refine ⟨
      fun y hy => ?_,
      fun y hy => ?_,
      fun hs => ?_,
      fun o hs => by rcases decl with ⟨⟩; exact ⟨hs.1, h.follow _ hs.2⟩,
      fun o r hs => by rcases decl with ⟨⟩; rfl,
      fun o hs hc => by rcases decl with ⟨⟩; exact ⟨hc.1, h.ctors _ hs.2 hc.2⟩,
      fun y hy => by rcases decl with ⟨⟩; exact hy.imp id (h.stores y),
      fun y hy => by rcases decl with ⟨⟩; exact hy.imp id (h.refDiscr y),
      fun H hk => by rcases decl with ⟨⟩; exact ⟨hk.1, hk.2.1, h.allH H hk.2.2⟩
    ⟩
    · rcases (Code.fv_jp _ _ _).1 hy with hy | hy
      · exact (Code.fv_jp _ _ _).2 (.inl hy)
      · exact (Code.fv_jp _ _ _).2 (.inr (h.fv y hy))
    · rcases (Code.jfv_jp _ _ _).1 hy with hy | ⟨hne, hy⟩
      · exact (Code.jfv_jp _ _ _).2 (.inl hy)
      · exact (Code.jfv_jp _ _ _).2 (.inr ⟨hne, h.jfv y hy⟩)
    · have hs := (Code.kindsSep_jp _ _).1 hs
      exact (Code.kindsSep_jp _ _).2 ⟨hs.1, fun hf => hs.2.1 (h.fv _ hf), hs.2.2.1, h.sep hs.2.2.2⟩
  | oset =>
    exact ⟨
      fun z hz => hz.imp_right (Or.imp_right (h.fv z)),
      h.jfv,
      h.sep,
      fun o hs => ⟨hs.1, h.follow _ hs.2⟩,
      fun o r hs => by simp only [attachCodeDecl, Code.setsAfter, h.sets _ r hs.2],
      fun o hs hc => h.ctors _ hs.2 hc,
      h.stores,
      h.refDiscr,
      fun H hk => ⟨hk.1, h.allH H hk.2⟩
    ⟩
  | uset | sset =>
    exact ⟨
      fun z hz => hz.imp_right (Or.imp_right (h.fv z)),
      h.jfv,
      h.sep,
      fun o hs => ⟨hs.1, h.follow _ hs.2⟩,
      fun o r hs => by simp only [attachCodeDecl, Code.setsAfter, h.sets _ r hs.2],
      fun o hs hc => h.ctors _ hs.2 hc,
      fun y hy => hy.imp id (h.stores y),
      h.refDiscr,
      fun H hk => ⟨hk.1, h.allH H hk.2⟩
    ⟩
  | setTag | inc | dec | del =>
    exact ⟨
      fun z hz => hz.imp_right (h.fv z),
      h.jfv,
      h.sep,
      fun o hs => h.follow _ hs,
      fun _ _ _ => rfl,
      fun o hs hc => h.ctors _ hs hc,
      h.stores,
      h.refDiscr,
      fun H hk => ⟨hk.1, h.allH H hk.2⟩
    ⟩
  | «fun» _ h => nomatch h

theorem Preserves.jpBody
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k : Code .impure}
    (h : Preserves b b')
    : Preserves (.jp ⟨j, n, ps, t, b⟩ k) (.jp ⟨j, n, ps, t, b'⟩ k) := by
  refine ⟨
    fun y hy => ?_,
    fun y hy => ?_,
    fun hs => ?_,
    fun o hs => ⟨h.follow _ hs.1, hs.2⟩,
    fun _ _ _ => rfl,
    fun o hs hc => ⟨h.ctors _ hs.1 hc.1, hc.2⟩,
    fun y hy => hy.imp (h.stores y) id,
    fun y hy => hy.imp (h.refDiscr y) id,
    fun H hk => ⟨hk.1, h.allH H hk.2.1, hk.2.2⟩
  ⟩
  · exact hy.imp_left (And.imp_right (h.fv y))
  · exact hy.imp_left (h.jfv y)
  · exact ⟨fun y hy => hs.1 y (h.jfv y hy), hs.2.1, h.sep hs.2.2.1, hs.2.2.2⟩

theorem Cases.updateAlts_updateAlts (cs : Cases .impure) (alts alts' : Array (Alt .impure))
    : (cs.updateAlts alts).updateAlts alts' = cs.updateAlts alts' := by
  cases cs; rfl

theorem Preserves.cases
    {cs : Cases .impure} {alts' : Array (Alt .impure)}
    (h : AltsRel (fun _ => Preserves) cs.alts.toList alts'.toList)
    : Preserves (.cases cs) (.cases (cs.updateAlts alts')) := by
  have hcorr : ∀ b ∈ (cs.updateAlts alts').alts, ∃ a ∈ cs.alts, Preserves a.getCode b.getCode := by
    grind [Cases.alts_updateAlts]
  refine ⟨
    fun y hy => ?_,
    fun y hy => ?_,
    fun hs => ?_,
    fun o hs => ?_,
    fun _ _ _ => rfl,
    fun o hs hc => ?_,
    fun y hy => ?_,
    fun y hy => ?_,
    fun H hk => ?_
  ⟩
  · rcases (Code.fv_cases _ _).1 hy with hy | ⟨b, hb, hy⟩
    · grind [Cases.discr_updateAlts, Code.fv_cases]
    · obtain ⟨a, ha, hr⟩ := hcorr b hb
      exact (Code.fv_cases _ _).2 (.inr ⟨a, ha, hr.fv y hy⟩)
  · obtain ⟨b, hb, hy⟩ := (Code.jfv_cases _ _).1 hy
    obtain ⟨a, ha, hr⟩ := hcorr b hb
    exact (Code.jfv_cases _ _).2 ⟨a, ha, hr.jfv y hy⟩
  · refine (Code.kindsSep_cases _).2 fun b hb => ?_
    obtain ⟨a, ha, hr⟩ := hcorr b hb
    exact hr.sep ((Code.kindsSep_cases _).1 hs a ha)
  · rw [Code.setsFollow_cases] at hs ⊢
    intro b hb
    obtain ⟨a, ha, hr⟩ := hcorr b hb
    exact hr.follow _ (hs a ha)
  · rw [Code.ctorsCovered_cases] at hc ⊢
    intro b hb
    obtain ⟨a, ha, hr⟩ := hcorr b hb
    exact hr.ctors _ ((Code.setsFollow_cases _ _).1 hs a ha) (hc a ha)
  · rw [Code.stores_cases] at hy ⊢
    obtain ⟨b, hb, hy⟩ := hy
    obtain ⟨a, ha, hr⟩ := hcorr b hb
    exact ⟨a, ha, hr.stores y hy⟩
  · rw [Code.refDiscr_cases'] at hy ⊢
    rcases hy with ⟨hd, info, k', h', hm, hi⟩ | ⟨b, hb, hy⟩
    · rw [Cases.discr_updateAlts] at hd
      rw [Cases.alts_updateAlts] at hm
      obtain ⟨k, hk, hm'⟩ := AltsRel.ctor_mem_right h (by simpa using hm)
      exact .inl ⟨hd, info, k, hk, by simpa using hm', hi⟩
    · obtain ⟨a, ha, hr⟩ := hcorr b hb
      exact .inr ⟨a, ha, hr.refDiscr y hy⟩
  · refine Code.AllH.updateAlts h.infos (fun b hb => ?_) hk
    obtain ⟨a, ha, hr⟩ := hcorr b (by rw [Cases.alts_updateAlts]; exact hb)
    exact ⟨a, ha, hr.allH H⟩

/-! ## Alternatives indexed by position -/

theorem AltsRel.of_getElem {R : Option CtorInfo → Code .impure → Code .impure → Prop}
    : {l₁ l₂ : List (Alt .impure)} → l₁.length = l₂.length
      → (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), AltRel R l₁[i] l₂[i])
      → AltsRel R l₁ l₂
  | [], [], _, _ => trivial
  | a :: l₁, b :: l₂, hlen, h => ⟨
    h 0 (by simp) (by simp),
    AltsRel.of_getElem (by simpa using hlen) fun i h₁ h₂ =>
      h (i + 1) (by simpa using h₁) (by simpa using h₂)
  ⟩
  | [], _ :: _, hlen, _
  | _ :: _, [], hlen, _ => by
    simp at hlen

theorem altRel_updateCode
    {R : Option CtorInfo → Code .impure → Code .impure → Prop}
    (a : Alt .impure)
    {k k' : Code .impure} (h : R (Alt.info? a) k k')
    : AltRel R (a.updateCode k) (a.updateCode k') := by
  rw [Alt.updateCode_eq, Alt.updateCode_eq]
  cases a with
  | ctorAlt => exact ⟨rfl, h⟩
  | default => exact h
  | alt _ _ _ h => nomatch h

theorem altRel_self_updateCode
    {R : Option CtorInfo → Code .impure → Code .impure → Prop}
    (a : Alt .impure)
    {k' : Code .impure} (h : R (Alt.info? a) a.getCode k')
    : AltRel R a (a.updateCode k') := by
  rw [Alt.updateCode_eq]
  cases a with
  | ctorAlt => exact ⟨rfl, h⟩
  | default => exact h
  | alt _ _ _ h => nomatch h

/-! ## Sequences of `let`s -/

def AllLets (K : List (CodeDecl .impure)) : Prop := ∀ e ∈ K, ∃ d, e = .let d

theorem AllLets.tail {e : CodeDecl .impure} {K : List (CodeDecl .impure)} (h : AllLets (e :: K))
    : AllLets K := fun e' he' =>
  h e' (List.mem_cons_of_mem _ he')

theorem foldr_lets_jfv
    {K : List (CodeDecl .impure)} (hK : AllLets K) (C : Code .impure) (y : FVarId)
    : Code.jfv (K.foldr attachCodeDecl C) y ↔ Code.jfv C y := by
  induction K with
  | nil => rfl
  | cons e K ih =>
    obtain ⟨d, rfl⟩ := hK e List.mem_cons_self
    exact ih hK.tail

theorem foldr_lets_sep {K : List (CodeDecl .impure)} (hK : AllLets K) (C : Code .impure)
    : Code.KindsSep (K.foldr attachCodeDecl C)
      ↔ (∀ d, CodeDecl.let d ∈ K → ¬ Code.jfv C d.fvarId) ∧ Code.KindsSep C := by
  induction K with
  | nil => simp
  | cons e K ih =>
    obtain ⟨d, rfl⟩ := hK e List.mem_cons_self
    simp only [List.foldr_cons, attachCodeDecl, Code.KindsSep, ih hK.tail, foldr_lets_jfv hK.tail,
      List.mem_cons, CodeDecl.let.injEq]
    constructor <;> grind

theorem foldr_lets_allH
    {H : Head → Prop} {K : List (CodeDecl .impure)} (hK : AllLets K) (C : Code .impure)
    : Code.AllH H (K.foldr attachCodeDecl C)
      ↔ (∀ d, CodeDecl.let d ∈ K → H (.let d)) ∧ Code.AllH H C := by
  induction K with
  | nil => simp
  | cons e K ih =>
    obtain ⟨d, rfl⟩ := hK e List.mem_cons_self
    simp only [List.foldr_cons, attachCodeDecl, Code.all_let, Head.lift_let, ih hK.tail,
      List.mem_cons, CodeDecl.let.injEq, forall_eq_or_imp, and_assoc]

theorem foldr_lets_isSet
    {K : List (CodeDecl .impure)} (hK : AllLets K) {C : Code .impure} (hC : Code.isSet C = false)
    : Code.isSet (K.foldr attachCodeDecl C) = false := by
  cases K with
  | nil => exact hC
  | cons e K =>
    obtain ⟨d, rfl⟩ := hK e List.mem_cons_self
    rfl

theorem foldr_lets_follow
    {K : List (CodeDecl .impure)} (hK : AllLets K)
    {C C' : Code .impure} (h : ∀ o, Code.SetsFollow o C → Code.SetsFollow o C')
    : ∀ o,
      Code.SetsFollow o (K.foldr attachCodeDecl C)
        → Code.SetsFollow o (K.foldr attachCodeDecl C') := by
  induction K with
  | nil => exact h
  | cons e K ih =>
    obtain ⟨d, rfl⟩ := hK e List.mem_cons_self
    exact fun _ hs => ih hK.tail _ hs

theorem foldr_lets_ctors
    {K : List (CodeDecl .impure)} (hK : AllLets K)
    {C C' : Code .impure} (hC : Code.isSet C = false) (hC' : Code.isSet C' = false)
    (h : Code.CtorsCovered C → Code.CtorsCovered C')
    : Code.CtorsCovered (K.foldr attachCodeDecl C)
      → Code.CtorsCovered (K.foldr attachCodeDecl C') := by
  induction K with
  | nil => exact h
  | cons e K ih =>
    obtain ⟨d, rfl⟩ := hK e List.mem_cons_self
    intro hc
    simp only [List.foldr_cons, attachCodeDecl] at hc ⊢
    rw [Code.ctorsCovered_let] at hc ⊢
    refine ⟨?_, ih hK.tail hc.2⟩
    have he
        : Code.setsAfter d.fvarId (K.foldr attachCodeDecl C')
          = Code.setsAfter d.fvarId (K.foldr attachCodeDecl C) := by
      rw [Code.setsAfter_of_not_isSet (foldr_lets_isSet hK.tail hC),
        Code.setsAfter_of_not_isSet (foldr_lets_isSet hK.tail hC')]
    have h0 := hc.1
    revert h0
    generalize d.value = v
    cases v <;> first | (intro h0; exact ObjSetsCover.congr he h0) | (intro; trivial)

theorem foldr_lets_stores
    {K : List (CodeDecl .impure)} (hK : AllLets K)
    {C C' : Code .impure} {y : FVarId} (h : Code.Stores y C' → Code.Stores y C)
    : Code.Stores y (K.foldr attachCodeDecl C') → Code.Stores y (K.foldr attachCodeDecl C) := by
  induction K with
  | nil => exact h
  | cons e K ih =>
    obtain ⟨d, rfl⟩ := hK e List.mem_cons_self
    exact ih hK.tail

theorem foldr_lets_refDiscr
    {K : List (CodeDecl .impure)} (hK : AllLets K)
    {C C' : Code .impure} {y : FVarId} (h : Code.RefDiscr y C' → Code.RefDiscr y C)
    : Code.RefDiscr y (K.foldr attachCodeDecl C') → Code.RefDiscr y (K.foldr attachCodeDecl C) := by
  induction K with
  | nil => exact h
  | cons e K ih =>
    obtain ⟨d, rfl⟩ := hK e List.mem_cons_self
    exact ih hK.tail

/-! ## Moving a projection into the alternatives -/

/-- The values that `pushProj` moves. -/
def IsProj : LetValue .impure → Prop
  | .oproj .. | .uproj .. | .sproj .. => True
  | _ => False

/-- A projection is stuck or produces a unique value. -/
theorem Impure.LetValue.wp_det_of_isProj
    {sig : Sigs} {Δ : Env} {ρ : ValEnv} {type : Expr} {t : Impure.Trace} {K : Impure.Post}
    {v : LetValue .impure} (hv : IsProj v) (h : LetValue.wp sig Δ ρ type v t K)
    : ∃ r, K t r ∧ ∀ K' : Impure.Post, K' t r → LetValue.wp sig Δ ρ type v t K' := by
  cases v <;> simp only [IsProj] at hv
    <;> simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure] at h ⊢ <;> grind

section Sink

variable {b : LetDecl .impure} {cs : Cases .impure} {alts' : Array (Alt .impure)}

/-- The alternatives after moving `b` into some of them. -/
abbrev SinkRel (b : LetDecl .impure) (k k' : Code .impure) : Prop :=
  k' = .let b k ∨ (k' = k ∧ ¬ Code.fv k b.fvarId)

/-- The side conditions on the `let`s that `b` moves past. -/
def SinkPast (b : LetDecl .impure) (K : List (CodeDecl .impure)) : Prop :=
  ∀ e ∈ K, ∃ d,
    e = .let d ∧ d.fvarId ≠ b.fvarId ∧ ¬ LetValue.fv b.value d.fvarId
      ∧ ¬ LetValue.fv d.value b.fvarId

theorem SinkPast.allLets {K : List (CodeDecl .impure)} (h : SinkPast b K) : AllLets K := fun e he =>
  (h e he).imp fun _ h => h.1

theorem sink_fv
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : ∀ (K : List (CodeDecl .impure)),
      SinkPast b K
        → ∀ y,
          Code.fv (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) y
            → (Code.fv (K.foldr attachCodeDecl (.cases cs)) y ∧ y ≠ b.fvarId)
              ∨ LetValue.fv b.value y
  | [], _, y, hy => by
    simp only [List.foldr_nil] at hy ⊢
    rcases (Code.fv_cases _ _).1 hy with hy | ⟨a', ha', hy⟩
    · rw [Cases.discr_updateAlts] at hy
      exact .inl ⟨(Code.fv_cases _ _).2 (.inl hy), hy ▸ hd⟩
    · rw [Cases.alts_updateAlts] at ha'
      obtain ⟨a, ha, hr⟩ := halts.exists_of_mem_right (by simpa using ha')
      have ha : a ∈ cs.alts := by simpa using ha
      rcases hr with hr | ⟨hr, hnf⟩ <;> rw [hr] at hy
      · rcases hy with hy | ⟨hne, hy⟩
        · exact .inr hy
        · exact .inl ⟨(Code.fv_cases _ _).2 (.inr ⟨a, ha, hy⟩), hne⟩
      · exact .inl ⟨(Code.fv_cases _ _).2 (.inr ⟨a, ha, hy⟩), fun he => hnf (he ▸ hy)⟩
  | e :: K, hK, y, hy => by
    obtain ⟨d, rfl, -, -, hdv⟩ := hK e List.mem_cons_self
    simp only [List.foldr_cons, attachCodeDecl] at hy ⊢
    rcases hy with hy | ⟨hne, hy⟩
    · exact .inl ⟨.inl hy, fun he => hdv (he ▸ hy)⟩
    · rcases sink_fv hd halts K (fun e' he' => hK e' (List.mem_cons_of_mem _ he')) y hy with
        ⟨hy, hne'⟩ | hy
      · exact .inl ⟨.inr ⟨hne, hy⟩, hne'⟩
      · exact .inr hy

theorem sink_alts
    (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    {a' : Alt .impure} (ha' : a' ∈ (cs.updateAlts alts').alts)
    : ∃ a ∈ cs.alts, SinkRel b a.getCode a'.getCode := by
  grind [Cases.alts_updateAlts]

theorem sink_jfv
    (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    (y : FVarId) (hy : Code.jfv (.cases (cs.updateAlts alts')) y)
    : Code.jfv (.cases cs) y := by
  obtain ⟨a', ha', hy⟩ := (Code.jfv_cases _ _).1 hy
  obtain ⟨a, ha, hr⟩ := sink_alts halts ha'
  rcases hr with hr | ⟨hr, -⟩ <;> rw [hr] at hy <;> exact (Code.jfv_cases _ _).2 ⟨a, ha, hy⟩

theorem Preserves.sink
    (hb : IsProj b.value)
    {K : List (CodeDecl .impure)} (hK : SinkPast b K)
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : Preserves (.let b (K.foldr attachCodeDecl (.cases cs)))
      (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) := by
  have hL := hK.allLets
  have hna : LetValue.isAlloc b.value = false := by
    revert hb; cases b.value <;> simp [IsProj, LetValue.isAlloc]
  have hsalt
      : ∀ a' ∈ (cs.updateAlts alts').alts, ∃ a ∈ cs.alts,
        (Code.SetsFollow none a.getCode → Code.SetsFollow none a'.getCode)
          ∧ (Code.CtorsCovered a.getCode → Code.CtorsCovered a'.getCode)
          ∧ (∀ y, Code.Stores y a'.getCode → Code.Stores y a.getCode)
          ∧ (∀ y, Code.RefDiscr y a'.getCode → Code.RefDiscr y a.getCode) := by
    intro a' ha'
    obtain ⟨a, ha, hr⟩ := sink_alts halts ha'
    refine ⟨a, ha, ?_⟩
    rcases hr with hr | ⟨hr, -⟩ <;> rw [hr]
    · refine ⟨fun h => ?_, fun h => ⟨?_, h⟩, fun _ h => h, fun _ h => h⟩
      · rw [Code.setsFollow_let, hna]; exact h
      · revert hb; generalize b.value = v; cases v <;> simp [IsProj]
    · exact ⟨id, id, fun _ => id, fun _ => id⟩
  refine ⟨
    fun y hy => ?_,
    fun y hy => ?_,
    fun hs => ?_,
    fun o hs => ?_,
    fun o r hs => ?_,
    fun o hs hc => ?_,
    fun y hy => ?_,
    fun y hy => ?_,
    fun H hk => ?_
  ⟩
  · rcases sink_fv hd halts K hK y hy with ⟨hy, hne⟩ | hy
    · exact .inr ⟨hne, hy⟩
    · exact .inl hy
  · rw [foldr_lets_jfv hL] at hy
    exact (foldr_lets_jfv hL _ y).2 (sink_jfv halts y hy)
  · obtain ⟨hx, hs⟩ := hs
    rw [foldr_lets_jfv hL] at hx
    rw [foldr_lets_sep hL] at hs ⊢
    refine ⟨fun d hd hj => hs.1 d hd (sink_jfv halts _ hj), (Code.kindsSep_cases _).2 ?_⟩
    intro a' ha'
    obtain ⟨a, ha, hr⟩ := sink_alts halts ha'
    have hsa := (Code.kindsSep_cases _).1 hs.2 a ha
    rcases hr with hr | ⟨hr, -⟩ <;> rw [hr]
    · exact ⟨fun hj => hx ((Code.jfv_cases _ _).2 ⟨a, ha, hj⟩), hsa⟩
    · exact hsa
  · rw [Code.setsFollow_let, hna] at hs
    have :=
      foldr_lets_follow hL (C := .cases cs) (C' := .cases (cs.updateAlts alts'))
        (fun o h => by
          rw [Code.setsFollow_cases] at h ⊢
          intro a' ha'
          obtain ⟨a, ha, hf, -⟩ := hsalt a' ha'
          exact hf (h a ha))
        none hs
    exact this.of_not_isSet (foldr_lets_isSet hL rfl)
  · rw [Code.setsAfter_of_not_isSet (foldr_lets_isSet hL rfl)]; rfl
  · rw [Code.setsFollow_let, hna] at hs
    rw [Code.ctorsCovered_let] at hc
    refine foldr_lets_ctors hL rfl rfl (fun h => ?_) hc.2
    rw [Code.ctorsCovered_cases] at h ⊢
    intro a' ha'
    obtain ⟨a, ha, -, hcv, -⟩ := hsalt a' ha'
    exact hcv (h a ha)
  · refine foldr_lets_stores hL (fun h => ?_) hy
    rw [Code.stores_cases] at h ⊢
    obtain ⟨a', ha', hs⟩ := h
    obtain ⟨a, ha, -, -, hst, -⟩ := hsalt a' ha'
    exact ⟨a, ha, hst y hs⟩
  · refine foldr_lets_refDiscr hL (fun h => ?_) hy
    rw [Code.refDiscr_cases'] at h ⊢
    rcases h with ⟨hd', info, k', h', hm, hi⟩ | ⟨a', ha', hs⟩
    · rw [Cases.discr_updateAlts] at hd'
      rw [Cases.alts_updateAlts] at hm
      obtain ⟨k, hk, hm'⟩ := AltsRel.ctor_mem_right halts (by simpa using hm)
      exact .inl ⟨hd', info, k, hk, by simpa using hm', hi⟩
    · grind
  · obtain ⟨hb, hk⟩ := hk
    replace hk := (foldr_lets_allH hL _).1 hk
    refine (foldr_lets_allH hL _).2 ⟨hk.1, Code.AllH.updateAlts halts.infos (fun a' ha' => ?_) hk.2⟩
    obtain ⟨a, ha, hr⟩ := sink_alts halts (by rw [Cases.alts_updateAlts]; exact ha')
    refine ⟨a, ha, fun h => ?_⟩
    rcases hr with hr | ⟨hr, -⟩ <;> rw [hr]
    · exact ⟨hb, h⟩
    · exact h

end Sink

/-! ## Relations that `pushProjGo` establishes -/

/--
The closure properties of a relation `R` between code that make `Code.pushProjGo` relate its input
to its output: `R` is a preorder, a congruence for the instructions in front of a `cases`, for join
point bodies and for alternatives, and it holds when a projection moves into the alternatives.
-/
structure PushClosed (R : Code .impure → Code .impure → Prop) : Prop where
  refl : ∀ c, R c c
  trans : ∀ {a b c : Code .impure}, R a b → R b c → R a c
  attach
    : ∀ (d : CodeDecl .impure) {T T' : Code .impure},
      R T T' → R (attachCodeDecl d T) (attachCodeDecl d T')
  jpBody
    : ∀ {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k : Code .impure},
      R b b' → R (.jp ⟨j, n, ps, t, b⟩ k) (.jp ⟨j, n, ps, t, b'⟩ k)
  cases
    : ∀ {cs : Cases .impure} {alts' : Array (Alt .impure)},
      AltsRel (fun _ => R) cs.alts.toList alts'.toList
        → R (.cases cs) (.cases (cs.updateAlts alts'))
  sink
    : ∀ {b : LetDecl .impure} {cs : Cases .impure} {alts' : Array (Alt .impure)}
        {K : List (CodeDecl .impure)},
      IsProj b.value → SinkPast b K → (∀ d, CodeDecl.let d ∈ K → IsProj d.value)
        → cs.discr ≠ b.fvarId → AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList
        → R (.let b (K.foldr attachCodeDecl (.cases cs)))
          (K.foldr attachCodeDecl (.cases (cs.updateAlts alts')))

theorem PushClosed.of_eq
    {R : Code .impure → Code .impure → Prop} (hR : PushClosed R) {a b : Code .impure} (h : a = b)
    : R a b :=
  h ▸ hR.refl a

theorem PushClosed.attachCodeDecls
    {R : Code .impure → Code .impure → Prop} (hR : PushClosed R)
    (ds : Array (CodeDecl .impure))
    {T T' : Code .impure} (h : R T T')
    : R (attachCodeDecls ds T) (attachCodeDecls ds T') := by
  rw [attachCodeDecls_eq_foldr, attachCodeDecls_eq_foldr]
  induction ds.toList with
  | nil => exact h
  | cons d ds ih => exact hR.attach d ih

theorem Preserves.pushClosed : PushClosed Preserves := ⟨
  Preserves.refl,
  Preserves.trans,
  Preserves.attach,
  Preserves.jpBody,
  Preserves.cases,
  fun hb hK _ hd halts => Preserves.sink hb hK hd halts
⟩

/-! ## `pushProjsGo` -/

/--
`e` may precede `e'`: if both are `let`s, they bind different variables and `e` does not read the
variable of `e'`.
-/
def Sep (e e' : CodeDecl .impure) : Prop :=
  ∀ d d', e = .let d → e' = .let d' → d.fvarId ≠ d'.fvarId ∧ ¬ LetValue.fv d.value d'.fvarId

theorem Sep.of_not_let {e e' : CodeDecl .impure} (h : ∀ d', e' ≠ .let d') : Sep e e' :=
  fun _ d' _ he' => absurd he' (h d')

/-- A projection `let` with a closed type. -/
def IsProjDecl (e : CodeDecl .impure) : Prop :=
  ∃ d, e = .let d ∧ IsProj d.value ∧ d.type.hasFVar = false

/-- `cs` with the declarations `p[i]` in front of alternative `i`. -/
def casesWith (cs : Cases .impure) (p : Array (Array (CodeDecl .impure))) : Code .impure :=
  .cases (cs.updateAlts (cs.alts.mapIdx fun i a => a.updateCode (attachCodeDecls p[i]! a.getCode)))

theorem getElem!_mapIdx_of_lt
    [Inhabited β] {xs : Array α} {f : Nat → α → β} {i : Nat} [Inhabited α] (h : i < xs.size)
    : (xs.mapIdx f)[i]! = f i xs[i]! := by
  rw [getElem!_pos (xs.mapIdx f) i (by simpa using h), Array.getElem_mapIdx, getElem!_pos xs i h]

theorem getElem!_map_of_lt
    [Inhabited β] {xs : Array α} {f : α → β} {i : Nat} [Inhabited α] (h : i < xs.size)
    : (xs.map f)[i]! = f xs[i]! := by
  rw [getElem!_pos (xs.map f) i (by simpa using h), Array.getElem_map, getElem!_pos xs i h]

theorem attachCodeDecls_singleton (e : CodeDecl .impure) (k : Code .impure)
    : attachCodeDecls #[e] k = attachCodeDecl e k := by
  simp [attachCodeDecls_eq_foldr]

/-- The state of `pushProjsGo` processing the declarations `D₀` in front of `cs`. -/
structure GoInv
    (cs : Cases .impure) (D₀ decls : Array (CodeDecl .impure))
    (pushed : Array (Array (CodeDecl .impure))) (altsUsed : Array FVarIdHashSet)
    (ctx : Array (CodeDecl .impure)) (ctxUsed : FVarIdHashSet)
    : Prop where
  pushed_size : pushed.size = cs.alts.size
  used_size : altsUsed.size = cs.alts.size
  altsUsed
    : ∀ i (h : i < cs.alts.size) y,
      Code.fv (attachCodeDecls pushed[i]! cs.alts[i].getCode) y → altsUsed[i]!.contains y = true
  ctxUsed
    : ∀ y,
      (y = cs.discr ∨ ∃ d, CodeDecl.let d ∈ ctx ∧ LetValue.fv d.value y) → ctxUsed.contains y = true
  ctx_proj : ∀ e ∈ ctx, IsProjDecl e
  decls_pairwise : decls.toList.Pairwise Sep
  decls_ctx : ∀ e ∈ decls, ∀ e' ∈ ctx, Sep e e'
  decls_pushed : ∀ i < cs.alts.size, ∀ e ∈ decls, ∀ e' ∈ pushed[i]!, Sep e e'
  pushed_pairwise : ∀ i < cs.alts.size, pushed[i]!.toList.Pairwise Sep
  pushed_mem : ∀ i < cs.alts.size, ∀ e ∈ pushed[i]!, e ∈ D₀ ∧ IsProjDecl e
  decls_mem : ∀ e ∈ decls, e ∈ D₀
  decls_types : ∀ e ∈ decls, ∀ d, e = .let d → d.type.hasFVar = false

/-- What the alternatives receive from `pushProjsGo`. -/
structure GoOut
    (cs : Cases .impure) (D₀ : Array (CodeDecl .impure)) (pushed : Array (Array (CodeDecl .impure)))
    : Prop where
  size : pushed.size = cs.alts.size
  pairwise : ∀ i < cs.alts.size, pushed[i]!.toList.Pairwise Sep
  mem : ∀ i < cs.alts.size, ∀ e ∈ pushed[i]!, e ∈ D₀ ∧ IsProjDecl e

theorem GoInv.out
    {cs D₀ decls pushed altsUsed ctx ctxUsed} (h : GoInv cs D₀ decls pushed altsUsed ctx ctxUsed)
    : GoOut cs D₀ pushed :=
  ⟨h.pushed_size, h.pushed_pairwise, h.pushed_mem⟩

theorem pairwise_push
    {l : Array (CodeDecl .impure)} {e : CodeDecl .impure} (h : (l.push e).toList.Pairwise Sep)
    : l.toList.Pairwise Sep ∧ ∀ e' ∈ l, Sep e' e := by
  grind

theorem push_step
    {R : Code .impure → Code .impure → Prop} (hR : PushClosed R)
    {cs : Cases .impure} {D₀ bs : Array (CodeDecl .impure)} {d : LetDecl .impure}
    {pushed : Array (Array (CodeDecl .impure))} {altsUsed : Array FVarIdHashSet}
    {ctx : Array (CodeDecl .impure)} {ctxUsed : FVarIdHashSet}
    (hinv : GoInv cs D₀ (bs.push (.let d)) pushed altsUsed ctx ctxUsed) (hp : IsProj d.value)
    (hu : ctxUsed.contains d.fvarId = false)
    : R (attachCodeDecls (bs.push (.let d)) (attachCodeDecls ctx.reverse (casesWith cs pushed)))
        (attachCodeDecls bs
          (attachCodeDecls ctx.reverse
            (casesWith cs
              (pushed.mapIdx fun i ds =>
                if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds))))
      ∧ GoInv cs D₀ bs
        (pushed.mapIdx fun i ds =>
          if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds)
        (altsUsed.map fun used =>
          if used.contains d.fvarId then (CodeDecl.let d).collectUsed used else used)
        ctx ctxUsed := by
  have hmem : CodeDecl.let d ∈ bs.push (.let d) := by simp
  have hdt : d.type.hasFVar = false := hinv.decls_types _ hmem d rfl
  obtain ⟨hpw, hsep⟩ := pairwise_push hinv.decls_pairwise
  have hnu : ∀ y, ctxUsed.contains y = true → y ≠ d.fvarId := by
    rintro y hy rfl; rw [hu] at hy; cases hy
  have hpushed
      : ∀ i (h : i < cs.alts.size),
        (pushed.mapIdx fun i ds =>
            if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds)[i]!
          = if altsUsed[i]!.contains d.fvarId then
              #[CodeDecl.let d] ++ pushed[i]!
            else
              pushed[i]! := fun i h =>
    getElem!_mapIdx_of_lt (by rw [hinv.pushed_size]; exact h)
  refine ⟨
    ?_,
    ⟨
      by simp [hinv.pushed_size],
      by simp [hinv.used_size],
      ?_,
      hinv.ctxUsed,
      hinv.ctx_proj,
      hpw,
      fun e he => hinv.decls_ctx e (by simp [he]),
      ?_,
      ?_,
      ?_,
      fun e he => hinv.decls_mem e (by simp [he]),
      fun e he => hinv.decls_types e (by simp [he])
    ⟩
  ⟩
  · rw [attachCodeDecls_push]
    refine hR.attachCodeDecls bs ?_
    simp only [attachCodeDecl, casesWith, attachCodeDecls_eq_foldr ctx.reverse]
    have hsink := fun hK hP hd halts =>
      hR.sink (b := d)
        (cs :=
          cs.updateAlts (cs.alts.mapIdx fun i a =>
            a.updateCode (attachCodeDecls pushed[i]! a.getCode)))
        (alts' :=
          cs.alts.mapIdx fun i a =>
            a.updateCode (attachCodeDecls
              (pushed.mapIdx fun i ds =>
                if altsUsed[i]!.contains d.fvarId then #[CodeDecl.let d] ++ ds else ds)[i]!
              a.getCode))
        (K := ctx.reverse.toList) hp hK hP hd halts
    simp only [Cases.updateAlts_updateAlts] at hsink
    refine hsink (fun e he => ?_) (fun d' hd' => ?_) ?_ ?_
    · have he' : e ∈ ctx := by simpa using he
      obtain ⟨d', rfl, -, -⟩ := hinv.ctx_proj e he'
      obtain ⟨hne, hfv⟩ := hinv.decls_ctx _ hmem _ he' d d' rfl rfl
      exact ⟨d', rfl, Ne.symm hne, hfv, fun hf => hnu _ (hinv.ctxUsed _ (.inr ⟨d', he', hf⟩)) rfl⟩
    · obtain ⟨d'', he, hp', -⟩ := hinv.ctx_proj _ (by simpa using hd')
      cases he
      exact hp'
    · rw [Cases.discr_updateAlts]
      exact hnu _ (hinv.ctxUsed _ (.inl rfl))
    · rw [Cases.alts_updateAlts]
      refine AltsRel.of_getElem (by simp) fun i h₁ h₂ => ?_
      have hi : i < cs.alts.size := by simpa using h₁
      simp only [Array.getElem_toList, Array.getElem_mapIdx]
      refine altRel_updateCode _ ?_
      rw [hpushed i hi]
      split
      · next hc =>
          left
          rw [attachCodeDecls_append, attachCodeDecls_singleton]
          rfl
      · next hc =>
          refine .inr ⟨rfl, fun hf => hc ?_⟩
          exact hinv.altsUsed i hi _ hf
  · intro i hi y hy
    rw [getElem!_map_of_lt (by rw [hinv.used_size]; exact hi)]
    rw [hpushed i hi] at hy
    split
    · next hc =>
        simp only [hc, ↓ reduceIte, attachCodeDecls_append, attachCodeDecls_singleton] at hy
        rw [CodeDecl.collectUsed_eq]
        refine Ref.CodeDecl.collectUsed_let_contains d hdt ?_
        rcases hy with hy | ⟨-, hy⟩
        · exact .inr hy
        · exact .inl (hinv.altsUsed i hi y hy)
    · next hc =>
        simp only [hc, Bool.false_eq_true, ↓ reduceIte] at hy
        exact hinv.altsUsed i hi y hy
  · grind [GoInv, IsProj, casesWith]
  · grind [GoInv, IsProj, casesWith]
  · intro i hi e he
    rw [hpushed i hi] at he
    split at he
    · rcases (by simpa using he : e = .let d ∨ e ∈ pushed[i]!) with rfl | he
      · exact ⟨hinv.decls_mem _ hmem, d, rfl, hp, hdt⟩
      · exact hinv.pushed_mem i hi e he
    · exact hinv.pushed_mem i hi e he

theorem skip_step
    {cs : Cases .impure} {D₀ bs : Array (CodeDecl .impure)} {d : LetDecl .impure}
    {pushed : Array (Array (CodeDecl .impure))} {altsUsed : Array FVarIdHashSet}
    {ctx : Array (CodeDecl .impure)} {ctxUsed : FVarIdHashSet}
    (hinv : GoInv cs D₀ (bs.push (.let d)) pushed altsUsed ctx ctxUsed) (hp : IsProj d.value)
    (C : Code .impure)
    : attachCodeDecls (bs.push (.let d)) (attachCodeDecls ctx.reverse C)
        = attachCodeDecls bs (attachCodeDecls (ctx.push (.let d)).reverse C)
      ∧ GoInv cs D₀ bs pushed altsUsed (ctx.push (.let d))
        ((CodeDecl.let d).collectUsed ctxUsed) := by
  have hmem : CodeDecl.let d ∈ bs.push (.let d) := by simp
  have hdt : d.type.hasFVar = false := hinv.decls_types _ hmem d rfl
  obtain ⟨hpw, hsep⟩ := pairwise_push hinv.decls_pairwise
  refine ⟨
    ?_,
    ⟨
      hinv.pushed_size,
      hinv.used_size,
      hinv.altsUsed,
      ?_,
      ?_,
      hpw,
      ?_,
      fun i hi e he => hinv.decls_pushed i hi e (by simp [he]),
      hinv.pushed_pairwise,
      hinv.pushed_mem,
      fun e he => hinv.decls_mem e (by simp [he]),
      fun e he => hinv.decls_types e (by simp [he])
    ⟩
  ⟩
  · grind [attachCodeDecls_push, Array.reverse_push, attachCodeDecls_append,
      attachCodeDecls_singleton]
  · intro y hy
    rw [CodeDecl.collectUsed_eq]
    refine Ref.CodeDecl.collectUsed_let_contains d hdt ?_
    rcases hy with hy | ⟨d', hd', hy⟩
    · exact .inl (hinv.ctxUsed y (.inl hy))
    · rcases (by simpa using hd' : CodeDecl.let d' ∈ ctx ∨ d' = d) with hd' | rfl
      · exact .inl (hinv.ctxUsed y (.inr ⟨d', hd', hy⟩))
      · exact .inr hy
  · intro e he
    rcases (by simpa using he : e ∈ ctx ∨ e = .let d) with he | rfl
    · exact hinv.ctx_proj e he
    · exact ⟨d, rfl, hp, hdt⟩
  · grind [GoInv, IsProj]

theorem pushProjsGo_rel
    {R : Code .impure → Code .impure → Prop} (hR : PushClosed R)
    (cs : Cases .impure) (D₀ : Array (CodeDecl .impure))
    : ∀ (n : Nat) (decls : Array (CodeDecl .impure)),
      decls.size = n
        → ∀ (pushed : Array (Array (CodeDecl .impure))) (altsUsed : Array FVarIdHashSet)
            (ctx : Array (CodeDecl .impure)) (ctxUsed : FVarIdHashSet),
          GoInv cs D₀ decls pushed altsUsed ctx ctxUsed
            → R (attachCodeDecls decls (attachCodeDecls ctx.reverse (casesWith cs pushed)))
                (attachCodeDecls (pushProjsGo decls pushed altsUsed ctx ctxUsed).1
                  (casesWith cs (pushProjsGo decls pushed altsUsed ctx ctxUsed).2))
              ∧ GoOut cs D₀ (pushProjsGo decls pushed altsUsed ctx ctxUsed).2
  | 0, decls, hn, pushed, altsUsed, ctx, ctxUsed, hinv => by
    have he : decls = #[] := Array.eq_empty_of_size_eq_zero hn
    subst he
    rw [pushProjsGo]
    simp only [Array.isEmpty_empty, ↓ reduceIte, attachCodeDecls_empty]
    exact ⟨hR.refl _, hinv.out⟩
  | n + 1, decls, hn, pushed, altsUsed, ctx, ctxUsed, hinv => by
    have hne : decls.isEmpty = false := by
      cases h : decls.isEmpty
      · rfl
      · simp only [Array.isEmpty_iff_size_eq_zero] at h; omega
    have hdecls := Array.eq_push_pop_back!_of_size_ne_zero (xs := decls) (by omega)
    have hpop : decls.pop.size = n := by simp [hn]
    rw [pushProjsGo]
    simp only [hne, Bool.false_eq_true, ↓ reduceIte]
    generalize decls.back! = b at hdecls ⊢
    generalize decls.pop = bs at hdecls hpop ⊢
    subst hdecls
    have done
        : R (attachCodeDecls (bs.push b) (attachCodeDecls ctx.reverse (casesWith cs pushed)))
            (attachCodeDecls (bs.push b ++ ctx.reverse) (casesWith cs pushed))
          ∧ GoOut cs D₀ pushed :=
      ⟨hR.of_eq (attachCodeDecls_append _ _ _).symm, hinv.out⟩
    split
    · next d =>
        split
        all_goals
          first
          | exact done
          | (
              next heq =>
                have hp : IsProj d.value := by rw [heq]; trivial
                split
                · next hc =>
                    obtain ⟨h₁, hinv'⟩ := push_step hR hinv hp (by simpa using hc)
                    obtain ⟨ih₁, ih₂⟩ := pushProjsGo_rel hR cs D₀ n bs hpop _ _ _ _ hinv'
                    exact ⟨hR.trans h₁ ih₁, ih₂⟩
                · next hc =>
                    obtain ⟨h₁, hinv'⟩ := skip_step hinv hp (casesWith cs pushed)
                    obtain ⟨ih₁, ih₂⟩ := pushProjsGo_rel hR cs D₀ n bs hpop _ _ _ _ hinv'
                    exact ⟨hR.trans (hR.of_eq h₁) ih₁, ih₂⟩
            )
    · exact done

/-! ## `Code.pushProjGo` -/

/-- Preconditions of `Code.pushProjGo c decls`, where `decls` precede `c` in the original code. -/
structure Pre (decls : Array (CodeDecl .impure)) (c : Code .impure) : Prop where
  pairwise : decls.toList.Pairwise Sep
  fresh
    : ∀ e ∈ decls, ∀ d,
      e = .let d → d.fvarId ∉ Code.binders c ∧ ∀ z ∈ Code.binders c, ¬ LetValue.fv d.value z
  types : ∀ e ∈ decls, ∀ d, e = .let d → d.type.hasFVar = false
  hyg : Code.Hygienic c
  tc : Code.TypesClosed c

theorem Pre.empty {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : Pre #[] c :=
  ⟨by simp, by simp, by simp, hyg, tc⟩

theorem Pre.push
    {decls : Array (CodeDecl .impure)} {c k : Code .impure} (h : Pre decls c)
    (e : CodeDecl .impure) (hsep : ∀ a ∈ decls, Sep a e)
    (hfe
      : ∀ d, e = .let d → d.fvarId ∉ Code.binders k ∧ ∀ z ∈ Code.binders k, ¬ LetValue.fv d.value z)
    (hte : ∀ d, e = .let d → d.type.hasFVar = false)
    (hb : (Code.binders k).Sublist (Code.binders c)) (hyg : Code.Hygienic k)
    (tc : Code.TypesClosed k)
    : Pre (decls.push e) k := by
  refine ⟨?_, fun e' he' d hd => ?_, fun e' he' d hd => ?_, hyg, tc⟩
  · rw [Array.toList_push, List.pairwise_append]
    refine ⟨h.pairwise, by simp, fun a ha b hb' => ?_⟩
    rw [List.mem_singleton] at hb'
    subst hb'
    exact hsep a (by simpa using ha)
  · rcases (by simpa using he' : e' ∈ decls ∨ e' = e) with he' | rfl
    · obtain ⟨h₁, h₂⟩ := h.fresh e' he' d hd
      exact ⟨fun hm => h₁ (hb.subset hm), fun z hz => h₂ z (hb.subset hz)⟩
    · exact hfe d hd
  · rcases (by simpa using he' : e' ∈ decls ∨ e' = e) with he' | rfl
    · exact h.types e' he' d hd
    · exact hte d hd

theorem Pre.push_other
    {decls : Array (CodeDecl .impure)} {c k : Code .impure} (h : Pre decls c)
    (e : CodeDecl .impure) (he : ∀ d, e ≠ .let d)
    (hb : (Code.binders k).Sublist (Code.binders c)) (hyg : Code.Hygienic k)
    (tc : Code.TypesClosed k)
    : Pre (decls.push e) k :=
  h.push e
    (fun _ _ => Sep.of_not_let he)
    (fun d hd => absurd hd (he d))
    (fun d hd => absurd hd (he d))
    hb hyg tc

theorem Pre.push_let
    {decls : Array (CodeDecl .impure)} {d : LetDecl .impure} {k : Code .impure}
    (h : Pre decls (.let d k))
    : Pre (decls.push (.let d)) k := by
  have hn := h.hyg.1
  simp only [Code.binders, List.nodup_cons] at hn
  have hx : d.fvarId ∈ Code.binders (.let d k) := List.mem_cons_self
  have hsub : (Code.binders k).Sublist (Code.binders (.let d k)) := List.sublist_cons_self _ _
  refine h.push _
    (fun a ha d₁ d₂ h₁ h₂ => ?_)
    (fun d' hd => ?_)
    (fun d' hd => by cases hd; exact h.tc.1)
    hsub h.hyg.let_cont h.tc.2
  · cases h₂
    obtain ⟨hn₁, hn₂⟩ := h.fresh a ha d₁ h₁
    exact ⟨fun he => hn₁ (he ▸ hx), hn₂ _ hx⟩
  · cases hd
    exact ⟨hn.1, fun z hz hf => h.hyg.2 z (.inl (.inl hf)) (hsub.subset hz)⟩

theorem initInv {cs : Cases .impure} {decls : Array (CodeDecl .impure)} (h : Pre decls (.cases cs))
    : GoInv cs decls decls (cs.alts.map fun _ => #[]) (cs.alts.map (·.getCode.collectUsed)) #[]
      (({} : FVarIdHashSet).insert cs.discr) := by
  have hempty
      : ∀ i (hi : i < cs.alts.size),
        (cs.alts.map fun _ => (#[] : Array (CodeDecl .impure)))[i]! = #[] := fun i hi =>
    getElem!_map_of_lt hi
  refine ⟨
    by simp,
    by simp,
    fun i hi y hy => ?_,
    fun y hy => ?_,
    by simp,
    h.pairwise,
    by simp,
    fun i hi e _ e' he' => ?_,
    fun i hi => ?_,
    fun i hi e he => ?_,
    fun _ => id,
    h.types
  ⟩
  · rw [hempty i hi, attachCodeDecls_empty] at hy
    rw [getElem!_map_of_lt hi, getElem!_pos cs.alts i hi, Code.collectUsed_eq]
    exact Ref.Code.collectUsed_contains _
      ((Code.typesClosed_cases cs).1 h.tc |>.2 _ (Array.getElem_mem hi)) (.inr hy)
  · grind
  · rw [hempty i hi] at he'; simp at he'
  · rw [hempty i hi]; simp
  · rw [hempty i hi] at he; simp at he

/-- `Code.pushProjGo` relates its input to its output in every relation with `PushClosed`. -/
theorem Code.pushProjGo_rel {R : Code .impure → Code .impure → Prop} (hR : PushClosed R)
    : (c : Code .impure) → (decls : Array (CodeDecl .impure)) → Pre decls c
      → R (attachCodeDecls decls c) (PushProjSpec.Code.pushProjGo c decls)
  | .let d k, decls, h => by
    rw [PushProjSpec.Code.pushProjGo]
    have := Code.pushProjGo_rel hR k (decls.push (.let d)) h.push_let
    rwa [attachCodeDecls_push] at this
  | .jp decl k, decls, h => by
    rw [PushProjSpec.Code.pushProjGo]
    have htc := (Code.typesClosed_jp _ _).1 h.tc
    have hb := Code.pushProjGo_rel hR decl.value #[] (Pre.empty h.hyg.jp_value htc.2.2.1)
    rw [attachCodeDecls_empty] at hb
    rcases decl with ⟨j, n, ps, t, b⟩
    refine hR.trans (hR.attachCodeDecls decls (hR.jpBody (k := k) hb)) ?_
    have hsub : (Code.binders k).Sublist (Code.binders (.jp ⟨j, n, ps, t, b⟩ k)) := by
      rw [Code.binders_jp]
      exact (List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)
    have :=
      Code.pushProjGo_rel hR k (decls.push (.jp ⟨j, n, ps, t, PushProjSpec.Code.pushProjGo b #[]⟩))
        (h.push_other (k := k) (.jp ⟨j, n, ps, t, PushProjSpec.Code.pushProjGo b #[]⟩)
          (fun _ => nofun)
          hsub h.hyg.jp_cont htc.2.2.2)
    rw [attachCodeDecls_push] at this
    exact this
  | .cases cs, decls, h => by
    rw [PushProjSpec.Code.pushProjGo, PushProjSpec.Cases.pushProjs]
    dsimp only
    obtain ⟨h₁, hout⟩ := pushProjsGo_rel hR cs decls _ decls rfl _ _ _ _ (initInv h)
    generalize pushProjsGo decls (cs.alts.map fun _ => #[]) (cs.alts.map (·.getCode.collectUsed))
          #[] (({} : FVarIdHashSet).insert cs.discr)
        = r
      at h₁ hout ⊢
    refine hR.trans (hR.attachCodeDecls decls ?_) (hR.trans h₁ (hR.attachCodeDecls r.1 ?_))
    · simp only [Array.reverse_empty, attachCodeDecls_empty, casesWith]
      refine hR.cases (AltsRel.of_getElem (by simp) fun i h₁ h₂ => ?_)
      have hi : i < cs.alts.size := by simpa using h₁
      simp only [Array.getElem_toList, Array.getElem_mapIdx]
      refine altRel_self_updateCode _ ?_
      rw [getElem!_map_of_lt hi, attachCodeDecls_empty]
      exact hR.refl _
    · simp only [casesWith]
      have hcases := fun hr =>
        hR.cases
          (cs :=
            cs.updateAlts (cs.alts.mapIdx fun i a =>
              a.updateCode (attachCodeDecls r.2[i]! a.getCode)))
          (alts' :=
            cs.alts.attach.mapIdx fun i ⟨alt, _⟩ =>
              alt.updateCode (PushProjSpec.Code.pushProjGo alt.getCode r.2[i]!))
          hr
      simp only [Cases.updateAlts_updateAlts] at hcases
      refine hcases ?_
      rw [Cases.alts_updateAlts]
      refine AltsRel.of_getElem (by simp) fun i h₁ h₂ => ?_
      have hi : i < cs.alts.size := by simpa using h₁
      have hm : cs.alts[i] ∈ cs.alts := Array.getElem_mem hi
      simp only [Array.getElem_toList, Array.getElem_mapIdx, Array.getElem_attach]
      refine altRel_updateCode _ (Code.pushProjGo_rel hR cs.alts[i].getCode r.2[i]! ?_)
      refine ⟨
        hout.pairwise i hi,
        fun e he d hd => ?_,
        fun e he d hd => ?_,
        h.hyg.alt hm,
        (Code.typesClosed_cases cs).1 h.tc |>.2 _ hm
      ⟩
      · obtain ⟨h₁, h₂⟩ := h.fresh e (hout.mem i hi e he).1 d hd
        have hsub := Code.binders_sublist_of_mem hm
        exact ⟨fun hx => h₁ (hsub.subset hx), fun z hz => h₂ z (hsub.subset hz)⟩
      · exact h.types e (hout.mem i hi e he).1 d hd
  | .oset _ _ _ k _, decls, h
  | .uset _ _ _ k _, decls, h
  | .sset _ _ _ _ _ k _, decls, h
  | .setTag _ _ k _, decls, h
  | .inc _ _ _ _ k _, decls, h
  | .dec _ _ _ _ _ k _, decls, h
  | .del _ k _, decls, h => by
    rw [PushProjSpec.Code.pushProjGo]
    refine hR.trans (hR.of_eq ?_)
      (Code.pushProjGo_rel hR k _
        (h.push_other (k := k) _
          (fun _ => nofun)
          (.refl _) (h.hyg.cont rfl (fun z hz => by simp [Code.fv, hz]) fun _ => id) h.tc.2))
    rw [attachCodeDecls_push]
    rfl
  | .jmp .., decls, _
  | .return .., decls, _
  | .unreach .., decls, _ => by
    rw [PushProjSpec.Code.pushProjGo]
    exact hR.refl _
  | .fun _ _ h, _, _ => nomatch h
termination_by c => sizeOf c

theorem Code.pushProj_rel
    {R : Code .impure → Code .impure → Prop} (hR : PushClosed R)
    {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : R c (PushProjSpec.Code.pushProj c) := by
  have := Code.pushProjGo_rel hR c #[] (Pre.empty hyg tc)
  rwa [attachCodeDecls_empty] at this

theorem Code.pushProj_preserves {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : Preserves c (PushProjSpec.Code.pushProj c) :=
  Code.pushProj_rel Preserves.pushClosed hyg tc

end Lean.Compiler.LCNF.PushProjSpec.Refine

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine

/-! ## Declarations -/

theorem Decl.value_pushProj_code {decl : Decl .impure} {c : Code .impure} (h : decl.value = .code c)
    : (PushProjSpec.Decl.pushProj decl).value = .code (PushProjSpec.Code.pushProj c) := by
  simp only [PushProjSpec.Decl.pushProj, h, DeclValue.mapCode]

theorem Decl.value_pushProj_extern
    {decl : Decl .impure} {e : ExternAttrData} (h : decl.value = .extern e)
    : (PushProjSpec.Decl.pushProj decl).value = .extern e := by
  simp only [PushProjSpec.Decl.pushProj, h, DeclValue.mapCode]

theorem Rel.code_back {d d' : Decl .impure} (hr : Rel d d')
    : (∃ c, d'.value = .code c) → ∃ c, d.value = .code c := fun hc =>
  have hr' : InternalizeSpec.Decl.Renames (Decl.pushProj d) d' := hr
  DeclValue.code_of_mapCode (DeclValue.code_back hr'.value (fun _ _ h => h) hc)

@[simp]
theorem Decl.params_pushProj (decl : Decl .impure)
    : (PushProjSpec.Decl.pushProj decl).params = decl.params :=
  rfl

@[simp]
theorem Decl.name_pushProj (decl : Decl .impure)
    : (PushProjSpec.Decl.pushProj decl).name = decl.name :=
  rfl

theorem Decl.pushProj_invariants
    {decl : Decl .impure} (hwf : Decl.WF decl) (htc : Decl.TypesClosed decl)
    : Decl.Closed (PushProjSpec.Decl.pushProj decl)
      ∧ Decl.KindsSep (PushProjSpec.Decl.pushProj decl)
      ∧ Decl.CasesWF (PushProjSpec.Decl.pushProj decl)
      ∧ Decl.TypesClosed (PushProjSpec.Decl.pushProj decl) := by
  rcases hv : decl.value with c | e
  · have hyg := hwf.hygienic hv
    have tc := htc.code hv
    have hr := Code.pushProj_preserves hyg tc
    have hcl := hwf.closed
    simp only [Decl.Closed, hv] at hcl
    simp only [Decl.Closed, Decl.KindsSep, Decl.CasesWF, Decl.TypesClosed, Decl.AllH, Decl.All,
      Decl.value_pushProj_code hv]
    exact ⟨
      ⟨fun x hx => hcl.1 x (hr.fv x hx), fun x hx => hcl.2 x (hr.jfv x hx)⟩,
      hr.sep (Code.Hygienic.kindsSep c hyg),
      hr.allH _ (hwf.casesWF' hv),
      hr.allH _ tc
    ⟩
  · simp only [Decl.Closed, Decl.KindsSep, Decl.CasesWF, Decl.TypesClosed, Decl.AllH, Decl.All,
      Decl.value_pushProj_extern hv]
    exact ⟨trivial, trivial, trivial, trivial⟩

end Lean.Compiler.LCNF.PushProjSpec
