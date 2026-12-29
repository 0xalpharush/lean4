module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.RRLemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ReadIn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.SetsFollow
import all Lean.Compiler.LCNF.Basic

/-!
`Code.RRDead X T JL W c₁ c₂` refines `Code.RR` for the liveness of reset targets and tokens: every
inserted `reset` resets a variable of the fixed set `X`, its token is in `T`, and its target is not
read after it, where the join points outside `c₂` read as `JL` says and those of `c₂` read as their
bodies in `c₂`. `W` are the tokens in scope that the inserted `reuse`s may use, and the token of an
inserted `reuse` is not read after it.

If the reset targets of `c₁` are disjoint from `X` and `T`, the `reset`s of `c₁` that are dead
stay dead (`Code.RRDead.resetsDead`), and likewise for the tokens of its `reuse`s
(`Code.RRDead.reusesDead`). Two steps with disjoint target and token sets compose
(`Code.RRDead.trans`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

abbrev VarSet := FVarId → Prop

@[grind]
def VarSet.add (W : VarSet) (w : FVarId) : VarSet := fun y => y = w ∨ W y

/-- The join point reads in the continuation of `jp j ps b`, as in `Code.ReadIn`. -/
@[grind]
def JLExt (JL : FVarId → FVarId → Prop) (j : FVarId) (ps : Array (Param .impure)) (b : Code .impure)
    : FVarId → FVarId → Prop := fun j' y =>
  if j' = j then Code.ReadIn JL b y ∧ y ∉ ps.toList.map (·.fvarId) else JL j' y

mutual

/-- `Code.ReadIn JL c y` only depends on `JL · y`. -/
theorem Code.ReadIn.mono_at
    {JL JL' : FVarId → FVarId → Prop} {y : FVarId} (hJ : ∀ j, JL' j y → JL j y)
    : ∀ c : Code .impure, Code.ReadIn JL' c y → Code.ReadIn JL c y
  | .let decl k, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.ReadIn.mono_at hJ k))
  | .jp ⟨j, _, ps, _, b⟩ k, h => by
    simp only [Code.ReadIn] at h ⊢
    refine Code.ReadIn.mono_at (fun j' hz => ?_) k h
    by_cases hj : j' = j
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact ⟨Code.ReadIn.mono_at hJ b hz.1, hz.2⟩
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact hJ j' hz
  | .jmp j as, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_left (hJ j)
  | .cases ⟨_, _, d, ⟨alts⟩⟩, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (Alts.ReadIn.mono_at hJ alts)
  | .return x, h =>
    h
  | .unreach _, h =>
    h
  | .sset x _ _ _ _ k _, h
  | .uset x _ _ k _, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (Or.imp_right (Code.ReadIn.mono_at hJ k))
  | .oset .., h
  | .setTag .., h
  | .inc .., h
  | .dec .., h
  | .del .., h
  | .fun .., h => by
    simp only [Code.ReadIn] at h

theorem Alts.ReadIn.mono_at
    {JL JL' : FVarId → FVarId → Prop} {y : FVarId} (hJ : ∀ j, JL' j y → JL j y)
    : ∀ alts : List (Alt .impure), Alts.ReadIn JL' alts y → Alts.ReadIn JL alts y
  | [], h => h
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => by
    simp only [Alts.ReadIn] at h ⊢
    exact h.imp (Code.ReadIn.mono_at hJ k) (Alts.ReadIn.mono_at hJ alts)

end

/-! ## The relation -/

mutual

inductive Code.RRDead (X T : VarSet)
  : (FVarId → FVarId → Prop) → VarSet → Code .impure → Code .impure → Prop
  | reset {JL W c₁ c₂} (w : FVarId) (bn : Name) (ty : Expr) (n : Nat) (x : FVarId)
    : X x → T w → ¬ Code.ReadIn JL c₂ x → Code.RRDead X T JL (W.add w) c₁ c₂
      → Code.RRDead X T JL W c₁ (.let ⟨w, bn, ty, .reset n x⟩ c₂)
  | let {JL W} (decl : LetDecl .impure) {k₁ k₂}
    : Code.RRDead X T JL W k₁ k₂ → Code.RRDead X T JL W (.let decl k₁) (.let decl k₂)
  | reuse
    {JL W}
    (decl : LetDecl .impure) (w : FVarId) (i : CtorInfo) (u : Bool) (ys : Array (Arg .impure))
    {k₁ k₂}
    : W w → ¬ Code.ReadIn JL k₂ w → decl.value = .ctor i ys → Code.RRDead X T JL W k₁ k₂
      → Code.RRDead X T JL W (.let decl k₁)
        (.let { decl with value := .reuse w i u ys } k₂)
  | jp {JL W} (j : FVarId) (bn : Name) (ps₁ ps₂ : Array (Param .impure)) (ty : Expr) {b₁ b₂ k₁ k₂}
    : Params.BorrowEq ps₁ ps₂ → Code.RRDead X T JL W b₁ b₂
      → Code.RRDead X T (JLExt JL j ps₂ b₂) W k₁ k₂
      → Code.RRDead X T JL W (.jp ⟨j, bn, ps₁, ty, b₁⟩ k₁) (.jp ⟨j, bn, ps₂, ty, b₂⟩ k₂)
  | cases {JL W} (tn : Name) (rt : Expr) (d : FVarId) {alts₁ alts₂}
    : Alts.RRDead X T JL W alts₁ alts₂
      → Code.RRDead X T JL W (.cases ⟨tn, rt, d, ⟨alts₁⟩⟩) (.cases ⟨tn, rt, d, ⟨alts₂⟩⟩)
  | sset {JL W} (x : FVarId) (i offset : Nat) (y : FVarId) (ty : Expr) {k₁ k₂}
    : Code.RRDead X T JL W k₁ k₂
      → Code.RRDead X T JL W (.sset x i offset y ty k₁) (.sset x i offset y ty k₂)
  | uset {JL W} (x : FVarId) (i : Nat) (y : FVarId) {k₁ k₂}
    : Code.RRDead X T JL W k₁ k₂ → Code.RRDead X T JL W (.uset x i y k₁) (.uset x i y k₂)
  | return {JL W} (x : FVarId) : Code.RRDead X T JL W (.return x) (.return x)
  | jmp {JL W} (j : FVarId) (args : Array (Arg .impure))
    : Code.RRDead X T JL W (.jmp j args) (.jmp j args)
  | unreach {JL W} (type : Expr) : Code.RRDead X T JL W (.unreach type) (.unreach type)

inductive Alts.RRDead (X T : VarSet)
  : (FVarId → FVarId → Prop) → VarSet → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {JL W} : Alts.RRDead X T JL W [] []
  | ctorAlt {JL W} (info : CtorInfo) {k₁ k₂ alts₁ alts₂}
    : Code.RRDead X T JL W k₁ k₂ → Alts.RRDead X T JL W alts₁ alts₂
      → Alts.RRDead X T JL W (.ctorAlt info k₁ :: alts₁) (.ctorAlt info k₂ :: alts₂)
  | default {JL W} {k₁ k₂ alts₁ alts₂}
    : Code.RRDead X T JL W k₁ k₂ → Alts.RRDead X T JL W alts₁ alts₂
      → Alts.RRDead X T JL W (.default k₁ :: alts₁) (.default k₂ :: alts₂)

end

mutual

/-- The discriminants of the `cases` of `c` are in `P`. -/
def Code.DiscrsIn (P : VarSet) : Code .impure → Prop
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.DiscrsIn P k
  | .jp ⟨_, _, _, _, b⟩ k => Code.DiscrsIn P b ∧ Code.DiscrsIn P k
  | .cases ⟨_, _, d, ⟨alts⟩⟩ => P d ∧ Alts.DiscrsIn P alts
  | .jmp .. | .return .. | .unreach .. | .fun .. => True

def Alts.DiscrsIn (P : VarSet) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.DiscrsIn P k ∧ Alts.DiscrsIn P alts

end

mutual

/-- The join points declared in `c`. -/
def Code.jps : Code .impure → List FVarId
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.jps k
  | .jp ⟨j, _, _, _, b⟩ k => j :: (Code.jps b ++ Code.jps k)
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.jps alts
  | .jmp .. | .return .. | .unreach .. | .fun .. => []

def Alts.jps : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.jps k ++ Alts.jps alts

end

/-! ## Basic properties -/

mutual

/-- A condition on all code holds of the join points. -/
theorem Code.All.jps {P : Code .impure → Prop}
    : ∀ {c : Code .impure},
      Code.All P c → ∀ j ∈ Code.jps c, ∃ decl k, decl.fvarId = j ∧ P (.jp decl k)
  | .jp ⟨i, n, ps, t, b⟩ k, h, j, hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨⟨j, n, ps, t, b⟩, k, rfl, h.1⟩
    · exact (List.mem_append.1 hj).elim (Code.All.jps h.2.1 j) (Code.All.jps h.2.2 j)
  | .cases ⟨_, _, _, ⟨_⟩⟩, h, j, hj =>
    Alts.All.jps h.2 j hj
  | .let _ k, h, j, hj
  | .oset _ _ _ k _, h, j, hj
  | .uset _ _ _ k _, h, j, hj
  | .sset _ _ _ _ _ k _, h, j, hj
  | .setTag _ _ k _, h, j, hj
  | .inc _ _ _ _ k _, h, j, hj
  | .dec _ _ _ _ _ k _, h, j, hj
  | .del _ k _, h, j, hj =>
    Code.All.jps (c := k) h.2 j hj
  | .jmp .., _, _, hj
  | .return .., _, _, hj
  | .unreach .., _, _, hj
  | .fun .., _, _, hj =>
    nomatch hj

theorem Alts.All.jps {P : Code .impure → Prop}
    : ∀ {alts : List (Alt .impure)},
      Alts.All P alts → ∀ j ∈ Alts.jps alts, ∃ decl k, decl.fvarId = j ∧ P (.jp decl k)
  | [], _, _, hj => nomatch hj
  | .ctorAlt _ _ _ :: _, h, j, hj
  | .default _ :: _, h, j, hj
  | .alt _ _ _ _ :: _, h, j, hj =>
    (List.mem_append.1 hj).elim (Code.All.jps h.1 j) (Alts.All.jps h.2 j)

end

mutual

theorem Code.RRDead.refl {X T : VarSet}
    : ∀ {JL : FVarId → FVarId → Prop} {W : VarSet} (c : Code .impure),
      Code.NoRC c → Code.RRDead X T JL W c c
  | _, _, .let decl k, h => .let decl (Code.RRDead.refl k h.2)
  | _, _, .jp ⟨j, bn, ps, t, b⟩ k, h =>
    .jp j bn ps ps t (Params.BorrowEq.refl ps) (Code.RRDead.refl b h.2.1) (Code.RRDead.refl k h.2.2)
  | _, _, .cases ⟨tn, rt, d, ⟨alts⟩⟩, h =>
    .cases tn rt d (Alts.RRDead.refl alts h.2)
  | _, _, .sset x i o y t k _, h =>
    .sset x i o y t (Code.RRDead.refl k h.2)
  | _, _, .uset x i y k _, h =>
    .uset x i y (Code.RRDead.refl k h.2)
  | _, _, .return x, _ =>
    .return x
  | _, _, .jmp j as, _ =>
    .jmp j as
  | _, _, .unreach t, _ =>
    .unreach t
  | _, _, .oset .., h
  | _, _, .setTag .., h
  | _, _, .inc .., h
  | _, _, .dec .., h
  | _, _, .del .., h =>
    nomatch h.root

theorem Alts.RRDead.refl {X T : VarSet}
    : ∀ {JL : FVarId → FVarId → Prop} {W : VarSet} (alts : List (Alt .impure)),
      Alts.NoRC alts → Alts.RRDead X T JL W alts alts
  | _, _, [], _ => .nil
  | _, _, .ctorAlt info k _ :: alts, h =>
    .ctorAlt info (Code.RRDead.refl k h.1) (Alts.RRDead.refl alts h.2)
  | _, _, .default k :: alts, h => .default (Code.RRDead.refl k h.1) (Alts.RRDead.refl alts h.2)

end

/-- Reads of variables that are neither reset nor tokens are reads of the input. -/
theorem Code.RRDead.readIn
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    {y : FVarId} (hX : ¬ X y) (hW : ¬ W y)
    {JL₁ JL₂ : FVarId → FVarId → Prop} (hJ : ∀ j, JL₂ j y → JL₁ j y)
    : Code.ReadIn JL₂ c₂ y → Code.ReadIn JL₁ c₁ y := by
  induction h using
        Code.RRDead.rec
          (motive_2 := fun _ W alts₁ alts₂ _ =>
            ¬ W y
              → ∀ {JL₁ JL₂ : FVarId → FVarId → Prop},
                (∀ j, JL₂ j y → JL₁ j y) → Alts.ReadIn JL₂ alts₂ y → Alts.ReadIn JL₁ alts₁ y)
      generalizing JL₁ JL₂
    <;> grind [Code.ReadIn, Alts.ReadIn, LetValue.fv]

theorem Code.RRDead.mono
    {X T X' : VarSet} {JL JL' : FVarId → FVarId → Prop} {W W' : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂) (hX : ∀ x, X x → X' x) (hW : ∀ w, W w → W' w)
    (hJ : ∀ x, X x ∨ T x ∨ W x → ∀ j, JL' j x → JL j x)
    : Code.RRDead X' T JL' W' c₁ c₂ := by
  induction h using
      Code.RRDead.rec
        (motive_2 := fun JL W alts₁ alts₂ _ =>
          ∀ {JL' : FVarId → FVarId → Prop} {W' : VarSet},
            (∀ w, W w → W' w) → (∀ x, X x ∨ T x ∨ W x → ∀ j, JL' j x → JL j x)
              → Alts.RRDead X' T JL' W' alts₁ alts₂)
    generalizing JL' W'
  case jp j bn ps₁ ps₂ ty _ _ _ _ hp _ _ ihb ihk =>
    refine .jp j bn ps₁ ps₂ ty hp (ihb hW hJ) (ihk hW fun x hx j' hj' => ?_)
    have := @Code.ReadIn.mono_at _ _ x (hJ x hx)
    grind
  all_goals grind [Code.RRDead, Alts.RRDead, Code.ReadIn.mono_at]

theorem Code.RRDead.monoT
    {X T T' : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂) (hT : ∀ x, T x → T' x)
    : Code.RRDead X T' JL W c₁ c₂ := by
  induction h using
      Code.RRDead.rec (motive_2 := fun JL W alts₁ alts₂ _ => Alts.RRDead X T' JL W alts₁ alts₂)
    <;> grind [Code.RRDead, Alts.RRDead]

mutual

/--
Composition of steps with disjoint target sets: the `reset`s and `reuse`s of the first step are
ordinary `let`s for the second one, which does not read the targets of the first one.
-/
theorem Code.RRDead.trans
    {X₁ X₂ X T₁ T₂ T : VarSet} {JL : FVarId → FVarId → Prop} {W₁ W₂ W : VarSet}
    {a b c : Code .impure} (h₁ : Code.RRDead X₁ T₁ JL W₁ a b) (h₂ : Code.RRDead X₂ T₂ JL W₂ b c)
    (hd : ∀ x, X₁ x → ¬ X₂ x ∧ ¬ T₂ x) (hT : ∀ w, W₂ w → T₂ w) (hT₁ : ∀ w, W₁ w → T₁ w)
    (hTT : ∀ x, T₁ x → ¬ X₂ x ∧ ¬ T₂ x) (hX₁ : ∀ x, X₁ x → X x) (hX₂ : ∀ x, X₂ x → X x)
    (hTs₁ : ∀ x, T₁ x → T x) (hTs₂ : ∀ x, T₂ x → T x) (hW₁ : ∀ w, W₁ w → W w)
    (hW₂ : ∀ w, W₂ w → W w)
    : Code.RRDead X T JL W a c :=
  match h₂ with
  | .reset w bn ty n x hx hw hr h₂ =>
    .reset w bn ty n x (hX₂ x hx) (hTs₂ w hw) hr
      (h₁.trans h₂ hd
        (fun _ h => h.elim (· ▸ hw) (hT _))
        hT₁ hTT hX₁ hX₂ hTs₁ hTs₂
        (fun _ h => .inr (hW₁ _ h))
        (fun _ h => h.imp_right (hW₂ _)))
  | .let decl h₂ =>
    match h₁ with
    | .reset w bn ty n x hx hw hr h₁ =>
      .reset w bn ty n x (hX₁ x hx) (hTs₁ w hw)
        (fun hr' => hr (h₂.readIn (hd x hx).1 (fun h => (hd x hx).2 (hT _ h)) (fun _ h => h) hr'))
        (h₁.trans h₂ hd hT
          (fun _ h => h.elim (· ▸ hw) (hT₁ _))
          hTT hX₁ hX₂ hTs₁ hTs₂
          (fun _ h => h.imp_right (hW₁ _))
          (fun _ h => .inr (hW₂ _ h)))
    | .let _ h₁ =>
      .let decl (h₁.trans h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
    | .reuse d w i u ys hw hrd hv h₁ =>
      .reuse d w i u ys (hW₁ _ hw)
        (fun hr' =>
          hrd (h₂.readIn (hTT w (hT₁ w hw)).1
            (fun h => (hTT w (hT₁ w hw)).2 (hT _ h))
            (fun _ h => h)
            hr'))
        hv (h₁.trans h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .reuse decl w i u ys hw hrd hv h₂ =>
    match h₁, hv with
    | .reset .., hv => nomatch hv
    | .let _ h₁, hv =>
      .reuse decl w i u ys (hW₂ _ hw) hrd hv (h₁.trans h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
    | .reuse .., hv => nomatch hv
  | .jp j bn ps₂ ps₃ ty hp₂ hb₂ hk₂ =>
    match h₁ with
    | .jp _ _ ps₁ _ _ hp₁ hb₁ hk₁ =>
      .jp j bn ps₁ ps₃ ty (hp₁.trans hp₂) (hb₁.trans hb₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
        ((hk₁.mono
            (fun _ h => h)
            (fun _ h => h)
            fun x hx j' hj' => by
              have hn : ¬ X₂ x ∧ ¬ W₂ x := by
                rcases hx with hx | hx | hx
                · exact ⟨(hd x hx).1, fun h => (hd x hx).2 (hT _ h)⟩
                · exact ⟨(hTT x hx).1, fun h => (hTT x hx).2 (hT _ h)⟩
                · exact ⟨(hTT x (hT₁ x hx)).1, fun h => (hTT x (hT₁ x hx)).2 (hT _ h)⟩
              unfold JLExt at hj' ⊢
              split at hj'
              · simp only [‹_ = _›, ↓ reduceIte]
                rw [hp₂.fvarIds] at hj'
                exact ⟨hb₂.readIn hn.1 hn.2 (fun _ h => h) hj'.1, hj'.2⟩
              · simp only [‹¬ _ = _›, ↓ reduceIte]; exact hj').trans hk₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁
          hTs₂ hW₁ hW₂)
  | .cases tn rt d h₂ =>
    match h₁ with
    | .cases _ _ _ h₁ => .cases tn rt d (h₁.trans h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .sset x i o y ty h₂ =>
    match h₁ with
    | .sset _ _ _ _ _ h₁ => .sset x i o y ty (h₁.trans h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .uset x i y h₂ =>
    match h₁ with
    | .uset _ _ _ h₁ => .uset x i y (h₁.trans h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .return x =>
    match h₁ with
    | .return _ => .return x
  | .jmp j as =>
    match h₁ with
    | .jmp _ _ => .jmp j as
  | .unreach t =>
    match h₁ with
    | .unreach _ => .unreach t

theorem Alts.RRDead.trans
    {X₁ X₂ X T₁ T₂ T : VarSet} {JL : FVarId → FVarId → Prop} {W₁ W₂ W : VarSet}
    {a b c : List (Alt .impure)} (h₁ : Alts.RRDead X₁ T₁ JL W₁ a b)
    (h₂ : Alts.RRDead X₂ T₂ JL W₂ b c) (hd : ∀ x, X₁ x → ¬ X₂ x ∧ ¬ T₂ x) (hT : ∀ w, W₂ w → T₂ w)
    (hT₁ : ∀ w, W₁ w → T₁ w) (hTT : ∀ x, T₁ x → ¬ X₂ x ∧ ¬ T₂ x) (hX₁ : ∀ x, X₁ x → X x)
    (hX₂ : ∀ x, X₂ x → X x) (hTs₁ : ∀ x, T₁ x → T x) (hTs₂ : ∀ x, T₂ x → T x)
    (hW₁ : ∀ w, W₁ w → W w) (hW₂ : ∀ w, W₂ w → W w)
    : Alts.RRDead X T JL W a c :=
  match h₂ with
  | .nil =>
    match h₁ with
    | .nil => .nil
  | .ctorAlt info hk₂ ha₂ =>
    match h₁ with
    | .ctorAlt _ hk₁ ha₁ =>
      .ctorAlt info (hk₁.trans hk₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
        (ha₁.trans ha₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .default hk₂ ha₂ =>
    match h₁ with
    | .default hk₁ ha₁ =>
      .default (hk₁.trans hk₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
        (ha₁.trans ha₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)

end

theorem Code.RRDead.resetsIn
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    {P : VarSet} (hX : ∀ x, X x → P x)
    : Code.ResetsIn P c₁ → Code.ResetsIn P c₂ := by
  induction h using
      Code.RRDead.rec
        (motive_2 := fun _ _ alts₁ alts₂ _ => Alts.ResetsIn P alts₁ → Alts.ResetsIn P alts₂)
    <;> grind [Code.ResetsIn, Alts.ResetsIn]

theorem Code.RRDead.discrsIn
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    {P : VarSet}
    : Code.DiscrsIn P c₁ → Code.DiscrsIn P c₂ := by
  induction h using
      Code.RRDead.rec
        (motive_2 := fun _ _ alts₁ alts₂ _ => Alts.DiscrsIn P alts₁ → Alts.DiscrsIn P alts₂)
    <;> grind [Code.DiscrsIn, Alts.DiscrsIn]

theorem Code.RRDead.jps
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    : Code.jps c₂ = Code.jps c₁ := by
  induction h using
      Code.RRDead.rec (motive_2 := fun _ _ alts₁ alts₂ _ => Alts.jps alts₂ = Alts.jps alts₁)
    <;> grind [Code.jps, Alts.jps]

/--
The `reset`s of `c₁` stay dead in `c₂` when their targets `P` are neither reset again nor
tokens, and the join points outside read them at most as for `c₁`; the inserted ones are dead by
definition.
-/
theorem Code.RRDead.resetsDead
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    {P : VarSet} {JL₁ : FVarId → FVarId → Prop}
    (hP : ∀ y, P y → ¬ X y ∧ ¬ T y) (hW : ∀ y, P y → ¬ W y) (hJ : ∀ y, P y → ∀ j, JL j y → JL₁ j y)
    : Code.ResetsIn P c₁ → Code.ResetsDead JL₁ c₁ → Code.ResetsDead JL c₂ := by
  induction h using
      Code.RRDead.rec
        (motive_2 := fun JL W alts₁ alts₂ _ =>
          (∀ y, P y → ¬ W y)
            → ∀ {JL₁ : FVarId → FVarId → Prop},
              (∀ y, P y → ∀ j, JL j y → JL₁ j y) → Alts.ResetsIn P alts₁ → Alts.ResetsDead JL₁ alts₁
                → Alts.ResetsDead JL alts₂)
    generalizing JL₁
  case jp JL W j _ ps₁ ps₂ _ _ _ _ _ hp hb hk ihb ihk =>
    refine fun hr hrd => ⟨ihb hW hJ hr.1 hrd.1, ihk hW (fun y hy j' hj' => ?_) hr.2 hrd.2⟩
    have := @hb.readIn _ _ _ _ _ _ y (hP y hy).1 (hW y hy) _ _ (hJ y hy)
    grind
  all_goals
    grind [Code.ResetsIn, Alts.ResetsIn, Code.ResetsDead, Alts.ResetsDead, Code.RRDead.readIn]

theorem Alts.RRDead.infos
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.RRDead X T JL W alts₁ alts₂)
    : alts₂.map Alt.info? = alts₁.map Alt.info? := by
  induction h using Alts.RRDead.rec (motive_1 := fun _ _ _ _ _ => True) <;> simp_all [Alt.info?]

/--
`Code.RRDead` preserves a condition on the instructions that holds of the inserted `reset`s, that
the change of a `ctor` into a `reuse` preserves, and that does not depend on borrow annotations.
-/
theorem Code.RRDead.allH
    {H : Head → Prop} (hreset : ∀ w bn ty n x, H (.let ⟨w, bn, ty, .reset n x⟩))
    (hreuse : ∀ (decl : LetDecl .impure) w (i : CtorInfo) u ys,
      decl.value = .ctor i ys → H (.let decl)
        → H (.let { decl with value := .reuse w i u ys }))
    (hjp : ∀ j bn ps₁ ps₂ t, Params.BorrowEq ps₁ ps₂ → H (.jp j bn ps₁ t) → H (.jp j bn ps₂ t))
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    : Code.AllH H c₁ → Code.AllH H c₂ := by
  induction h using
    Code.RRDead.rec (motive_2 := fun _ _ as as' _ => Alts.AllH H as → Alts.AllH H as') with
  | reset w bn ty n x _ _ _ _ ih => exact fun hc => ⟨hreset w bn ty n x, ih hc⟩
  | «let» d _ ih => exact fun hc => ⟨hc.1, ih hc.2⟩
  | reuse d w i u ys _ _ hv _ ih => exact fun hc => ⟨hreuse d w i u ys hv hc.1, ih hc.2⟩
  | jp j bn ps₁ ps₂ t hp _ _ ihb ihk =>
    exact fun hc => ⟨hjp j bn ps₁ ps₂ t hp hc.1, ihb hc.2.1, ihk hc.2.2⟩
  | cases tn rt d h ih =>
    exact fun hc => ⟨
      by
        simpa only [Head.lift_cases, Cases.alts, Cases.typeName, Cases.resultType, Cases.discr,
            h.infos]
          using hc.1,
      ih hc.2
    ⟩
  | sset _ _ _ _ _ _ ih | uset _ _ _ _ ih => exact fun hc => ⟨hc.1, ih hc.2⟩
  | ctorAlt _ _ _ ihk iha hc | default _ _ ihk iha hc => exact ⟨ihk hc.1, iha hc.2⟩
  | nil => trivial
  | _ => exact id

theorem Code.RRDead.noRC
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    : Code.NoRC c₁ → Code.NoRC c₂ :=
  h.allH (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ _ => trivial

theorem Code.RRDead.jfv
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    {y : FVarId}
    : Code.jfv c₂ y → Code.jfv c₁ y := by
  induction h using
      Code.RRDead.rec (motive_2 := fun _ _ alts₁ alts₂ _ => Alts.jfv alts₂ y → Alts.jfv alts₁ y)
    <;> grind [Code.jfv, Alts.jfv]

mutual

theorem Code.jps_sub : ∀ (c : Code .impure) {j : FVarId}, j ∈ Code.jps c → j ∈ Code.binders c
  | .let _ k, _, h => List.mem_cons_of_mem _ (Code.jps_sub k h)
  | .jp ⟨_, _, _, _, b⟩ k, _, h => by
    simp only [Code.jps, List.mem_cons, List.mem_append] at h
    simp only [Code.binders, List.mem_cons, List.mem_append]
    rcases h with h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr (Code.jps_sub b h))
    · exact .inr (Code.jps_sub k h)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, h =>
    Alts.jps_sub alts h
  | .oset _ _ _ k _, _, h
  | .uset _ _ _ k _, _, h
  | .sset _ _ _ _ _ k _, _, h
  | .setTag _ _ k _, _, h
  | .inc _ _ _ _ k _, _, h
  | .dec _ _ _ _ _ k _, _, h
  | .del _ k _, _, h =>
    Code.jps_sub k h
  | .jmp .., _, h
  | .return .., _, h
  | .unreach .., _, h
  | .fun .., _, h => by
    simp [Code.jps] at h

theorem Alts.jps_sub
    : ∀ (alts : List (Alt .impure)) {j : FVarId}, j ∈ Alts.jps alts → j ∈ Alts.binders alts
  | [], _, h => by simp [Alts.jps] at h
  | .ctorAlt _ k _ :: alts, _, h
  | .default k :: alts, _, h
  | .alt _ _ k _ :: alts, _, h => by
    simp only [Alts.jps, List.mem_append] at h
    simp only [Alts.binders, List.mem_append]
    exact h.imp (Code.jps_sub k) (Alts.jps_sub alts)

end

mutual

/-- The token of every `reuse` of `c` is not read after the `reuse`. -/
def Code.ReusesDead (JL : FVarId → FVarId → Prop) : Code .impure → Prop
  | .let decl k =>
    (∀ w info u as h, decl.value = .reuse w info u as h → ¬ Code.ReadIn JL k w)
      ∧ Code.ReusesDead JL k
  | .jp ⟨j, _, ps, _, b⟩ k =>
    Code.ReusesDead JL b ∧ Code.ReusesDead
      (fun j' y =>
        if j' = j then
          Code.ReadIn JL b y ∧ y ∉ ps.toList.map (·.fvarId)
        else
          JL j' y)
      k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ReusesDead JL alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.ReusesDead JL k
  | .jmp .. | .return .. | .unreach .. | .fun .. => True

def Alts.ReusesDead (JL : FVarId → FVarId → Prop) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ReusesDead JL k ∧ Alts.ReusesDead JL alts

end

/-- The token of every `reuse` of the body is not read after the `reuse`. -/
def Decl.ReusesDead (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ReusesDead (fun _ _ => False) c
  | .extern .. => True

mutual

/-- The tokens of the `reuse`s of `c` are in `P`. -/
def Code.ReusesIn (P : VarSet) : Code .impure → Prop
  | .let decl k => (∀ w info u as h, decl.value = .reuse w info u as h → P w) ∧ Code.ReusesIn P k
  | .jp ⟨_, _, _, _, b⟩ k => Code.ReusesIn P b ∧ Code.ReusesIn P k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.ReusesIn P alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.ReusesIn P k
  | .jmp .. | .return .. | .unreach .. | .fun .. => True

def Alts.ReusesIn (P : VarSet) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ReusesIn P k ∧ Alts.ReusesIn P alts

end

theorem Code.RRDead.reusesIn
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    {P : VarSet} (hT : ∀ x, T x → P x) (hW : ∀ x, W x → P x)
    : Code.ReusesIn P c₁ → Code.ReusesIn P c₂ := by
  induction h using
      Code.RRDead.rec
        (motive_2 := fun _ W alts₁ alts₂ _ =>
          (∀ x, W x → P x) → Alts.ReusesIn P alts₁ → Alts.ReusesIn P alts₂)
    <;> grind [Code.ReusesIn, Alts.ReusesIn]

/--
The `reuse`s of `c₁` stay dead in `c₂` when their tokens `P` are neither reset nor tokens of the
step, and the join points outside read them at most as for `c₁`; the inserted ones are dead by
definition.
-/
theorem Code.RRDead.reusesDead
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    {P : VarSet} {JL₁ : FVarId → FVarId → Prop}
    (hP : ∀ y, P y → ¬ X y ∧ ¬ T y ∧ ¬ W y) (hJ : ∀ y, P y → ∀ j, JL j y → JL₁ j y)
    : Code.ReusesIn P c₁ → Code.ReusesDead JL₁ c₁ → Code.ReusesDead JL c₂ := by
  induction h using
      Code.RRDead.rec
        (motive_2 := fun JL W alts₁ alts₂ _ =>
          (∀ y, P y → ¬ X y ∧ ¬ T y ∧ ¬ W y)
            → ∀ {JL₁ : FVarId → FVarId → Prop},
              (∀ y, P y → ∀ j, JL j y → JL₁ j y) → Alts.ReusesIn P alts₁ → Alts.ReusesDead JL₁ alts₁
                → Alts.ReusesDead JL alts₂)
    generalizing JL₁
  case jp JL W j _ ps₁ ps₂ _ _ _ _ _ hp hb hk ihb ihk =>
    refine fun hr hrd => ⟨ihb hP hJ hr.1 hrd.1, ihk hP (fun y hy j' hj' => ?_) hr.2 hrd.2⟩
    have := @hb.readIn _ _ _ _ _ _ y (hP y hy).1 (hP y hy).2.2 _ _ (hJ y hy)
    grind
  all_goals
    grind [Code.ReusesIn, Alts.ReusesIn, Code.ReusesDead, Alts.ReusesDead, Code.RRDead.readIn]

/-- The free variables of `c₂` are those of `c₁`, reset targets, and tokens in scope. -/
theorem Code.RRDead.fv
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDead X T JL W c₁ c₂)
    {y : FVarId}
    : Code.fv c₂ y → Code.fv c₁ y ∨ X y ∨ W y := by
  induction h using
      Code.RRDead.rec
        (motive_2 := fun _ W alts₁ alts₂ _ => Alts.fv alts₂ y → Alts.fv alts₁ y ∨ X y ∨ W y)
    <;> grind [Code.fv, Alts.fv, LetValue.fv]

end Lean.Compiler.LCNF.ResetReuseSpec
