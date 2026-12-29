module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Spec
import all Lean.Compiler.LCNF.Basic

/-!
Structural facts about `Code.RR`: monotonicity in the resettable variables and tokens,
reflexivity, composition, and preservation of jumps.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

/-- Inclusion of predicates on variables and constructors. -/
def Le (P Q : FVarId → CtorInfo → Prop) : Prop := ∀ y i, P y i → Q y i

attribute [grind] Tokens.add Resettable.add

theorem Le.refl (P : FVarId → CtorInfo → Prop) : Le P P := fun _ _ h => h

theorem Le.add {P Q : FVarId → CtorInfo → Prop} (h : Le P Q) (x : FVarId) (info : CtorInfo)
    : Le (Tokens.add P x info) (Tokens.add Q x info) := fun _ _ h' =>
  h'.imp id (h _ _)

theorem Le.add_right {P Q : FVarId → CtorInfo → Prop} (h : Le P Q) (x : FVarId) (info : CtorInfo)
    : Le P (Tokens.add Q x info) := fun _ _ h' =>
  Or.inr (h _ _ h')

theorem Le.addR {P Q : FVarId → CtorInfo → Prop} (h : Le P Q) (x : FVarId) (info : CtorInfo)
    : Le (Resettable.add P x info) (Resettable.add Q x info) := fun _ _ h' =>
  h'.imp id (h _ _)

theorem Code.RR.mono
    {R R' : Resettable} {W W' : Tokens} {c₁ c₂ : Code .impure}
    (h : Code.RR R W c₁ c₂) (hR : Le R R') (hW : Le W W')
    : Code.RR R' W' c₁ c₂ := by
  induction h using
        Code.RR.rec
          (motive_2 := fun R W d alts₁ alts₂ _ =>
            ∀ {R' W'}, Le R R' → Le W W' → Alts.RR R' W' d alts₁ alts₂)
      generalizing R' W'
    <;> grind [Code.RR, Alts.RR, Le, Le.add, Le.addR]

mutual

theorem Code.RR.refl {R : Resettable} {W : Tokens}
    : ∀ c : Code .impure, Code.NoRC c → Code.RR R W c c
  | .let decl k, h => .let decl (Code.RR.refl k h.2)
  | .jp ⟨j, bn, ps, t, b⟩ k, h =>
    .jp j bn ps ps t (Params.BorrowEq.refl ps) (Code.RR.refl b h.2.1) (Code.RR.refl k h.2.2)
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, h =>
    .cases tn rt d (Alts.RR.refl alts h.2)
  | .sset x i o y t k _, h =>
    .sset x i o y t (Code.RR.refl k h.2)
  | .uset x i y k _, h =>
    .uset x i y (Code.RR.refl k h.2)
  | .return x, _ =>
    .return x
  | .jmp j as, _ =>
    .jmp j as
  | .unreach t, _ =>
    .unreach t
  | .oset .., h
  | .setTag .., h
  | .inc .., h
  | .dec .., h
  | .del .., h =>
    nomatch h.root

theorem Alts.RR.refl {R : Resettable} {W : Tokens} {d : FVarId}
    : ∀ alts : List (Alt .impure), Alts.NoRC alts → Alts.RR R W d alts alts
  | [], _ => .nil
  | .ctorAlt info k _ :: alts, h => .ctorAlt info (Code.RR.refl k h.1) (Alts.RR.refl alts h.2)
  | .default k :: alts, h => .default (Code.RR.refl k h.1) (Alts.RR.refl alts h.2)

end

mutual

theorem Code.RR.noRC_right
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RR R W c₁ c₂)
    : Code.NoRC c₂ :=
  match h with
  | .reset _ _ _ _ _ _ h => ⟨trivial, h.noRC_right⟩
  | .let _ h | .reuse _ _ _ _ _ _ _ _ h | .sset _ _ _ _ _ h | .uset _ _ _ h =>
    ⟨trivial, h.noRC_right⟩
  | .jp _ _ _ _ _ _ hb hk => ⟨trivial, hb.noRC_right, hk.noRC_right⟩
  | .cases _ _ _ h => ⟨trivial, h.noRC_right⟩
  | .return _ | .jmp _ _ | .unreach _ => trivial

theorem Alts.RR.noRC_right
    {R : Resettable} {W : Tokens} {d : FVarId} {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.RR R W d alts₁ alts₂)
    : Alts.NoRC alts₂ :=
  match h with
  | .nil => trivial
  | .ctorAlt _ hk ha | .default hk ha => ⟨hk.noRC_right, ha.noRC_right⟩

end

mutual

/--
Composition: the `reset`s and `reuse`s introduced by the first step are ordinary `let`s for the
second one.
-/
theorem Code.RR.trans
    {R : Resettable} {W₁ W₂ W₃ : Tokens} {a b c : Code .impure}
    (h₁ : Code.RR R W₁ a b) (h₂ : Code.RR R W₂ b c) (hW₁ : Le W₁ W₃) (hW₂ : Le W₂ W₃)
    : Code.RR R W₃ a c :=
  match h₂ with
  | .reset w bn x info hx hi h₂ =>
    .reset w bn x info hx hi (h₁.trans h₂ (hW₁.add_right w info) (hW₂.add w info))
  | .let decl h₂ =>
    match h₁ with
    | .reset w bn x info hx hi h₁ =>
      .reset w bn x info hx hi (h₁.trans h₂ (hW₁.add w info) (hW₂.add_right w info))
    | .let _ h₁ =>
      .let decl (h₁.trans h₂ hW₁ hW₂)
    | .reuse d w info i ys hw hv hl h₁ =>
      .reuse d w info i ys (hW₁ _ _ hw) hv hl (h₁.trans h₂ hW₁ hW₂)
  | .reuse decl w info i ys hw hv hl h₂ =>
    match h₁, hv with
    | .reset .., hv => nomatch hv
    | .let _ h₁, hv => .reuse decl w info i ys (hW₂ _ _ hw) hv hl (h₁.trans h₂ hW₁ hW₂)
    | .reuse .., hv => nomatch hv
  | .jp j bn ps₂ ps₃ t hp₂ hb₂ hk₂ =>
    match h₁ with
    | .jp _ _ ps₁ _ _ hp₁ hb₁ hk₁ =>
      .jp j bn ps₁ ps₃ t (hp₁.trans hp₂) (hb₁.trans hb₂ hW₁ hW₂) (hk₁.trans hk₂ hW₁ hW₂)
  | .cases tn rt d h₂ =>
    match h₁ with
    | .cases _ _ _ h₁ => .cases tn rt d (h₁.trans h₂ hW₁ hW₂)
  | .sset x i o y t h₂ =>
    match h₁ with
    | .sset _ _ _ _ _ h₁ => .sset x i o y t (h₁.trans h₂ hW₁ hW₂)
  | .uset x i y h₂ =>
    match h₁ with
    | .uset _ _ _ h₁ => .uset x i y (h₁.trans h₂ hW₁ hW₂)
  | .return x =>
    match h₁ with
    | .return _ => .return x
  | .jmp j as =>
    match h₁ with
    | .jmp _ _ => .jmp j as
  | .unreach t =>
    match h₁ with
    | .unreach _ => .unreach t

theorem Alts.RR.trans
    {R : Resettable} {W₁ W₂ W₃ : Tokens} {d : FVarId} {a b c : List (Alt .impure)}
    (h₁ : Alts.RR R W₁ d a b) (h₂ : Alts.RR R W₂ d b c) (hW₁ : Le W₁ W₃) (hW₂ : Le W₂ W₃)
    : Alts.RR R W₃ d a c :=
  match h₂ with
  | .nil =>
    match h₁ with
    | .nil => .nil
  | .ctorAlt info hk₂ ha₂ =>
    match h₁ with
    | .ctorAlt _ hk₁ ha₁ => .ctorAlt info (hk₁.trans hk₂ hW₁ hW₂) (ha₁.trans ha₂ hW₁ hW₂)
  | .default hk₂ ha₂ =>
    match h₁ with
    | .default hk₁ ha₁ => .default (hk₁.trans hk₂ hW₁ hW₂) (ha₁.trans ha₂ hW₁ hW₂)

end

theorem Code.RR.trans'
    {R : Resettable} {W : Tokens} {a b c : Code .impure}
    (h₁ : Code.RR R W a b) (h₂ : Code.RR R W b c)
    : Code.RR R W a c :=
  h₁.trans h₂ (Le.refl W) (Le.refl W)

end Lean.Compiler.LCNF.ResetReuseSpec
