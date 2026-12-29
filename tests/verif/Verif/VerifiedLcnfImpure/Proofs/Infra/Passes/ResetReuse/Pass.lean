module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.RRLemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.LiveSound
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Placed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.PropagateBorrow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.MapM
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.DependsOn
import all Verif.VerifiedLcnfImpure.Base.PhaseExt
import all Verif.VerifiedLcnfImpure.Base.PropagateBorrow
import all Init.Data.Stream
import all Lean.Expr
import all Init.Meta.Defs

/-!
Specification of the monadic `insertResetReuse` pass (`Passes/ResetReuse.lean`).

A successful run on well-formed pre-RC declarations relates each input declaration to its output
by `RelR` (`passSpecR`, `passSpec`), establishing:
- the syntactic reset/reuse relation `Rel`;
- that every inserted `reset` targets an object of a constructor with fields (`Decl.ResetsRef`);
- that when the input has closed types, inserted `reset`s are placed only where `Decl.ResetsPlaced`
  allows (`insertResetReuse_run_placed`).

The specifications are partial because `Code.isFVarLiveIn`, `Decl.analyzePropagatedBorrows`, and
`checkSystem` can throw.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem InternalizeSpec ResetReuseProof

/-! ## Placement preservation (`QT`) -/

/--
`c'` is obtained from `c` by inserting `reset`s only where `Code.ResetsPlaced` allows them: for
every predicate `p` accepted by `P`, `Code.ResetsPlaced p` carries over from `c` to `c'`, together
with `Code.TypesClosed` and `Code.NoRC`.
-/
structure QT (P : (FVarId → Prop) → Prop) (c c' : Code .impure) : Prop where
  rp : ∀ p, P p → Code.ResetsPlaced p c → Code.ResetsPlaced p c'
  tc : Code.TypesClosed c → Code.TypesClosed c'
  norc : Code.NoRC c → Code.NoRC c'

/-- No `reset` at the start of the output. -/
abbrev QA : (FVarId → Prop) → Prop := fun _ => True

/-- A `reset` at the start of the output resets `x`. -/
abbrev QX (x : FVarId) : (FVarId → Prop) → Prop := fun p => p x

/-- `reset`s of any variable at the start of the output, as in a `cases` alternative. -/
abbrev QT0 : (FVarId → Prop) → Prop := fun p => ∀ y, p y

/-- Conditional placement preservation: `QT P c c'` holds whenever `c` has closed types. -/
def QTC (P : (FVarId → Prop) → Prop) (c c' : Code .impure) : Prop :=
  Code.TypesClosed c → QT P c c'

theorem QT.refl (P : (FVarId → Prop) → Prop) (c : Code .impure) : QT P c c :=
  ⟨fun _ _ h => h, id, id⟩

theorem QT.trans {P : (FVarId → Prop) → Prop} {a b c : Code .impure} (h₁ : QT P a b) (h₂ : QT P b c)
    : QT P a c :=
  ⟨fun p hp h => h₂.rp p hp (h₁.rp p hp h), fun h => h₂.tc (h₁.tc h), fun h => h₂.norc (h₁.norc h)⟩

theorem QT.mono
    {P P' : (FVarId → Prop) → Prop} (hP : ∀ p, P' p → P p) {c c' : Code .impure} (h : QT P c c')
    : QT P' c c' :=
  ⟨fun p hp => h.rp p (hP p hp), h.tc, h.norc⟩

theorem QTC.mono
    {P P' : (FVarId → Prop) → Prop} (hP : ∀ p, P' p → P p) {c c' : Code .impure} (h : QTC P c c')
    : QTC P' c c' := fun htc => (h htc).mono hP

theorem QTC.transP
    {P₁ P₂ : (FVarId → Prop) → Prop} (hP : ∀ p, P₂ p → P₁ p) {a b c : Code .impure}
    (h₁ : QTC P₁ a b) (h₂ : QTC P₂ b c) : QTC P₂ a c := fun htc =>
  ((h₁ htc).mono hP).trans (h₂ ((h₁ htc).tc htc))

theorem QT.let
    {P : (FVarId → Prop) → Prop} {k k' : Code .impure} (decl : LetDecl .impure) (h : QT QA k k')
    : QT P (.let decl k) (.let decl k') := ⟨
  fun _ _ hr => by
    rw [Code.resetsPlaced_let] at hr ⊢
    revert hr
    split
    · exact fun hr => ⟨hr.1, h.rp _ trivial hr.2⟩
    · exact h.rp _ trivial,
  fun ht => ⟨ht.1, h.tc ht.2⟩,
  fun hn => ⟨hn.1, h.norc hn.2⟩
⟩

/-- A `reset` of `x` right after `let decl` is allowed if `decl` is a `reset` or satisfies `PlaceOk`. -/
theorem QT.let_of
    {P : (FVarId → Prop) → Prop} {x : FVarId} {k k' : Code .impure}
    (decl : LetDecl .impure) (h : QT (QX x) k k')
    (hx : (∃ n y h, decl.value = .reset n y h) ∨ LetValue.PlaceOk decl.value x)
    : QT P (.let decl k) (.let decl k') := ⟨
  fun _ _ hr => by
    rw [Code.resetsPlaced_let] at hr ⊢
    rcases hx with ⟨n, y, h', he⟩ | hx
    · rw [he] at hr ⊢; exact ⟨hr.1, h.rp _ trivial hr.2⟩
    · generalize decl.value = v at hr hx ⊢
      cases v <;> first | exact ⟨hr.1, h.rp _ trivial hr.2⟩ | exact h.rp _ hx hr,
  fun ht => ⟨ht.1, h.tc ht.2⟩,
  fun hn => ⟨hn.1, h.norc hn.2⟩
⟩

theorem QT.sset
    {P : (FVarId → Prop) → Prop} {k k' : Code .impure}
    (x : FVarId) (i o : Nat) (y : FVarId) (t : Expr) (h : QT QA k k')
    : QT P (.sset x i o y t k) (.sset x i o y t k') :=
  ⟨fun _ _ hr => h.rp _ trivial hr, fun ht => ⟨trivial, h.tc ht.2⟩, fun hn => ⟨hn.1, h.norc hn.2⟩⟩

theorem QT.uset
    {P : (FVarId → Prop) → Prop} {k k' : Code .impure}
    (x : FVarId) (i : Nat) (y : FVarId) (h : QT QA k k')
    : QT P (.uset x i y k) (.uset x i y k') :=
  ⟨fun _ _ hr => h.rp _ trivial hr, fun ht => ⟨trivial, h.tc ht.2⟩, fun hn => ⟨hn.1, h.norc hn.2⟩⟩

theorem QT.sset_of
    {P : (FVarId → Prop) → Prop} {z : FVarId} {k k' : Code .impure}
    (x : FVarId) (i o : Nat) (y : FVarId) (t : Expr) (h : QT (QX z) k k') (hz : z = x ∨ z = y)
    : QT P (.sset x i o y t k) (.sset x i o y t k') :=
  ⟨fun _ _ hr => h.rp _ hz hr, fun ht => ⟨trivial, h.tc ht.2⟩, fun hn => ⟨hn.1, h.norc hn.2⟩⟩

theorem QT.uset_of
    {P : (FVarId → Prop) → Prop} {z : FVarId} {k k' : Code .impure}
    (x : FVarId) (i : Nat) (y : FVarId) (h : QT (QX z) k k') (hz : z = x ∨ z = y)
    : QT P (.uset x i y k) (.uset x i y k') :=
  ⟨fun _ _ hr => h.rp _ hz hr, fun ht => ⟨trivial, h.tc ht.2⟩, fun hn => ⟨hn.1, h.norc hn.2⟩⟩

theorem QT.jp_borrow
    {P : (FVarId → Prop) → Prop} {b b' k k' : Code .impure}
    (j : FVarId) (bn : Name) {ps ps' : Array (Param .impure)} (t : Expr)
    (hps : Params.BorrowEq ps ps') (hb : QT QA b b') (hk : QT QA k k')
    : QT P (.jp ⟨j, bn, ps, t, b⟩ k) (.jp ⟨j, bn, ps', t, b'⟩ k') := by
  refine ⟨
    fun _ _ hr => ⟨hb.rp _ trivial hr.1, hk.rp _ trivial hr.2⟩,
    fun ht => ⟨⟨ht.1.1, fun p hp => ?_⟩, hb.tc ht.2.1, hk.tc ht.2.2⟩,
    fun hn => ⟨hn.1, hb.norc hn.2.1, hk.norc hn.2.2⟩
  ⟩
  obtain ⟨q, hq, hqp⟩ := AlphaEqv.ListRel.exists_of_mem_right hps hp
  have hpq : p = { q with borrow := p.borrow } := hqp
  rw [show p.type = q.type by rw [hpq]]
  exact ht.1.2 q hq

theorem QT.reuse
    {P : (FVarId → Prop) → Prop} (decl : LetDecl .impure)
    {info' : CtorInfo} {ys : Array (Arg .impure)} {hh} (hv : decl.value = .ctor info' ys hh)
    (w : FVarId) (u : Bool) (k : Code .impure)
    : QT P (.let decl k)
      (.let { decl with value := .reuse w info' u ys } k) := by
  refine ⟨fun _ _ hr => ?_, id, id⟩
  rw [Code.resetsPlaced_let, hv] at hr
  rw [Code.resetsPlaced_let]
  exact Code.ResetsPlaced.mono (fun _ h => h.elim) hr

theorem QT.reset {x w : FVarId} {bn : Name} {n : Nat} {c c' : Code .impure} (h : QT QA c c')
    : QT (QX x) c (.let ⟨w, bn, ImpureType.tobject, .reset n x⟩ c') := ⟨
  fun _ hp hr => ⟨hp, h.rp _ trivial (Code.ResetsPlaced.mono (fun _ _ => trivial) hr)⟩,
  fun ht => ⟨Expr.hasFVar_const _ _, h.tc ht⟩,
  fun hn => ⟨trivial, h.norc hn⟩
⟩

/-! ## Steps of the transformation -/

/--
`Code.ResetsRef` carries over from `c` to `c'` for every `A` containing the resettable variables
`R`: every `reset` added in `c'` targets a constructor with fields.
-/
def ResetsStep (R : Resettable) (c c' : Code .impure) : Prop :=
  ∀ A : Resettable, Le R A → Code.ResetsRef A c → Code.ResetsRef A c'

/--
`c'` is related to `c` by `Code.RR R W`, its binders are those of `c` plus variables generated
from `g` to `g'`, it only adds `reset`s of constructors with fields, and when `c` has closed types
it preserves `Code.ResetsPlaced` for every predicate accepted by `P`.
-/
def Step
    (P : (FVarId → Prop) → Prop) (R : Resettable) (W : Tokens)
    (c c' : Code .impure) (g g' : NameGenerator) : Prop :=
  Code.RR R W c c' ∧ (∃ ts, Fresh g g' ts ∧ (Code.binders c').Perm (Code.binders c ++ ts))
    ∧ ResetsStep R c c' ∧ QTC P c c'

/-- `Step` for `cases` alternatives: the kind and constructor of each alternative are preserved. -/
def AltStep (R : Resettable) (W : Tokens) (d : FVarId)
    : Alt .impure → Alt .impure → NameGenerator → NameGenerator → Prop
  | .ctorAlt i k _, .ctorAlt i' k' _, g, g' => i' = i ∧ Step QT0 (R.add d i) W k k' g g'
  | .default k, .default k', g, g' => Step QT0 R W k k' g g'
  | _, _, _, _ => False

/-- `Chain` of a relation that ignores the name generators. -/
theorem chainQ {α β γ : Type} {R : α → γ → Prop} {f : β → γ}
    : ∀ {xs : List α} {ys : List β} {g g' : NameGenerator},
      Chain (fun a b (_ _ : NameGenerator) => R a (f b)) xs ys g g'
        → AlphaEqv.ListRel R xs (ys.map f)
  | [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _, _, ⟨_, ha, h⟩ => ⟨ha, chainQ h⟩
  | [], _ :: _, _, _, h
  | _ :: _, [], _, _, h =>
    h.elim

theorem Chain.altStep {R : Resettable} {W : Tokens} {d : FVarId}
    : ∀ {alts alts' : List (Alt .impure)} {g g' : NameGenerator},
      Chain (AltStep R W d) alts alts' g g'
        → Alts.RR R W d alts alts'
          ∧ (∃ ts, Fresh g g' ts ∧ (Alts.binders alts').Perm (Alts.binders alts ++ ts))
          ∧ (∀ A : Resettable, Le R A → Alts.ResetsRef A d alts → Alts.ResetsRef A d alts')
          ∧ (Alts.TypesClosed alts →
              (Alts.ResetsPlaced alts → Alts.ResetsPlaced alts')
                ∧ Alts.TypesClosed alts' ∧ (Alts.NoRC alts → Alts.NoRC alts'))
  | [], [], g, g', h => by
    cases h; exact ⟨.nil, ⟨[], Fresh.refl _, by simp⟩, fun _ _ h => h, fun _ => ⟨id, trivial, id⟩⟩
  | a :: as, a' :: as', g, g', h => by
    obtain ⟨g₁, ha, has⟩ := h
    obtain ⟨hr, ⟨ts₂, hf₂, hp₂⟩, hs₂, hq₂⟩ := Chain.altStep has
    cases a <;> cases a' <;> simp only [AltStep] at ha
    case default.default =>
      rename_i k k'
      obtain ⟨hrk, ⟨ts₁, hf₁, hp₁⟩, hs₁, hqk⟩ := ha
      refine ⟨
        .default hrk hr,
        ⟨ts₁ ++ ts₂, hf₁.trans hf₂, ?_⟩,
        fun A hA h => ⟨hs₁ A hA h.1, hs₂ A hA h.2⟩,
        fun htc =>
          let q₁ := hqk htc.1
          let q₂ := hq₂ htc.2
          ⟨fun h => ⟨q₁.rp _ (fun _ => trivial) h.1, q₂.1 h.2⟩, ⟨q₁.tc htc.1, q₂.2.1⟩,
            fun h => ⟨q₁.norc h.1, q₂.2.2 h.2⟩⟩
      ⟩
      simp only [Alts.binders_cons, Alt.getCode]; grind
    case ctorAlt.ctorAlt =>
      obtain ⟨rfl, hrk, ⟨ts₁, hf₁, hp₁⟩, hs₁, hqk⟩ := ha
      refine ⟨
        .ctorAlt _ hrk hr,
        ⟨ts₁ ++ ts₂, hf₁.trans hf₂, ?_⟩,
        fun A hA h => ⟨hs₁ _ (hA.addR _ _) h.1, hs₂ A hA h.2⟩,
        fun htc =>
          let q₁ := hqk htc.1
          let q₂ := hq₂ htc.2
          ⟨fun h => ⟨q₁.rp _ (fun _ => trivial) h.1, q₂.1 h.2⟩, ⟨q₁.tc htc.1, q₂.2.1⟩,
            fun h => ⟨q₁.norc h.1, q₂.2.2 h.2⟩⟩
      ⟩
      simp only [Alts.binders_cons, Alt.getCode]; grind
  | [], _ :: _, _, _, h
  | _ :: _, [], _, _, h =>
    h.elim

theorem Step.cases
    {P : (FVarId → Prop) → Prop} {R : Resettable} {W : Tokens} {tn : Name} {rt : Expr} {d : FVarId}
    {alts alts' : Array (Alt .impure)} {g g' : NameGenerator}
    (h : Chain (AltStep R W d) alts.toList alts'.toList g g')
    : Step P R W (.cases ⟨tn, rt, d, alts⟩) (.cases ⟨tn, rt, d, alts'⟩) g g' := by
  obtain ⟨hr, ⟨ts, hf, hp⟩, hs, hq⟩ := Chain.altStep h
  rcases alts with ⟨alts⟩
  rcases alts' with ⟨alts'⟩
  refine ⟨.cases tn rt d hr, ⟨ts, hf, hp⟩, hs, fun htc => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hq htc.2
  exact ⟨fun _ _ hr => h₁ hr, fun ht => ⟨ht.1, h₂⟩, fun hn => ⟨hn.1, h₃ hn.2⟩⟩

theorem Step.refl
    {P : (FVarId → Prop) → Prop} {R : Resettable} {W : Tokens}
    {c : Code .impure} (h : Code.NoRC c) (g : NameGenerator)
    : Step P R W c c g g :=
  ⟨Code.RR.refl c h, ⟨[], Fresh.refl g, by simp⟩, fun _ _ h => h, fun _ => QT.refl _ _⟩

theorem Step.transP
    {P₁ P₂ : (FVarId → Prop) → Prop} (hP : ∀ p, P₂ p → P₁ p)
    {R : Resettable} {W : Tokens} {a b c : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (h₁ : Step P₁ R W a b g₁ g₂) (h₂ : Step P₂ R W b c g₂ g₃)
    : Step P₂ R W a c g₁ g₃ := by
  obtain ⟨hr₁, ⟨ts₁, hf₁, hp₁⟩, hs₁, hq₁⟩ := h₁
  obtain ⟨hr₂, ⟨ts₂, hf₂, hp₂⟩, hs₂, hq₂⟩ := h₂
  refine ⟨hr₁.trans' hr₂, ⟨ts₁ ++ ts₂, hf₁.trans hf₂, ?_⟩,
    fun A hA h => hs₂ A hA (hs₁ A hA h), hq₁.transP hP hq₂⟩
  grind

theorem Step.trans
    {P : (FVarId → Prop) → Prop} {R : Resettable} {W : Tokens}
    {a b c : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (h₁ : Step P R W a b g₁ g₂) (h₂ : Step P R W b c g₂ g₃)
    : Step P R W a c g₁ g₃ :=
  h₁.transP (fun _ h => h) h₂

theorem Step.mono
    {P P' : (FVarId → Prop) → Prop} {R R' : Resettable} {W W' : Tokens}
    {c c' : Code .impure} {g g' : NameGenerator}
    (h : Step P R W c c' g g') (hP : ∀ p, P' p → P p) (hR : Le R R') (hW : Le W W')
    : Step P' R' W' c c' g g' :=
  ⟨h.1.mono hR hW, h.2.1, fun A hA => h.2.2.1 A fun y i hy => hA y i (hR y i hy), h.2.2.2.mono hP⟩

theorem Step.let
    {P : (FVarId → Prop) → Prop} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (decl : LetDecl .impure) (h : Step QA R W k k' g g')
    : Step P R W (.let decl k) (.let decl k') g g' := by
  obtain ⟨hr, ⟨ts, hf, hp⟩, hs, hq⟩ := h
  exact ⟨.let decl hr, ⟨ts, hf, by simpa [Code.binders] using hp⟩,
    fun A hA h => ⟨h.1, hs A hA h.2⟩, fun htc => QT.let decl (hq htc.2)⟩

theorem Step.let_of
    {P : (FVarId → Prop) → Prop} {x : FVarId} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (decl : LetDecl .impure) (h : Step (QX x) R W k k' g g')
    (hx : decl.type.hasFVar = false →
      (∃ n y h, decl.value = .reset n y h) ∨ LetValue.PlaceOk decl.value x)
    : Step P R W (.let decl k) (.let decl k') g g' := by
  obtain ⟨hr, ⟨ts, hf, hp⟩, hs, hq⟩ := h
  exact ⟨.let decl hr, ⟨ts, hf, by simpa [Code.binders] using hp⟩,
    fun A hA h => ⟨h.1, hs A hA h.2⟩, fun htc => QT.let_of decl (hq htc.2) (hx htc.1)⟩

theorem Step.sset
    {P : (FVarId → Prop) → Prop} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (x : FVarId) (i o : Nat) (y : FVarId) (t : Expr) (h : Step QA R W k k' g g')
    : Step P R W (.sset x i o y t k) (.sset x i o y t k') g g' := by
  obtain ⟨hr, ⟨ts, hf, hp⟩, hs, hq⟩ := h
  exact ⟨.sset x i o y t hr, ⟨ts, hf, by simpa [Code.binders] using hp⟩, hs,
    fun htc => QT.sset x i o y t (hq htc.2)⟩

theorem Step.sset_of
    {P : (FVarId → Prop) → Prop} {z : FVarId} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (x : FVarId) (i o : Nat) (y : FVarId) (t : Expr)
    (h : Step (QX z) R W k k' g g') (hz : z = x ∨ z = y)
    : Step P R W (.sset x i o y t k) (.sset x i o y t k') g g' := by
  obtain ⟨hr, ⟨ts, hf, hp⟩, hs, hq⟩ := h
  exact ⟨.sset x i o y t hr, ⟨ts, hf, by simpa [Code.binders] using hp⟩, hs,
    fun htc => QT.sset_of x i o y t (hq htc.2) hz⟩

theorem Step.uset
    {P : (FVarId → Prop) → Prop} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (x : FVarId) (i : Nat) (y : FVarId) (h : Step QA R W k k' g g')
    : Step P R W (.uset x i y k) (.uset x i y k') g g' := by
  obtain ⟨hr, ⟨ts, hf, hp⟩, hs, hq⟩ := h
  exact ⟨.uset x i y hr, ⟨ts, hf, by simpa [Code.binders] using hp⟩, hs,
    fun htc => QT.uset x i y (hq htc.2)⟩

theorem Step.uset_of
    {P : (FVarId → Prop) → Prop} {z : FVarId} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (x : FVarId) (i : Nat) (y : FVarId) (h : Step (QX z) R W k k' g g') (hz : z = x ∨ z = y)
    : Step P R W (.uset x i y k) (.uset x i y k') g g' := by
  obtain ⟨hr, ⟨ts, hf, hp⟩, hs, hq⟩ := h
  exact ⟨.uset x i y hr, ⟨ts, hf, by simpa [Code.binders] using hp⟩, hs,
    fun htc => QT.uset_of x i y (hq htc.2) hz⟩

theorem Step.jp
    {P : (FVarId → Prop) → Prop} {R : Resettable} {W : Tokens}
    {b b' k k' : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (j : FVarId) (bn : Name) {ps ps' : Array (Param .impure)} (t : Expr)
    (hps : Params.BorrowEq ps ps') (hb : Step QA R W b b' g₁ g₂) (hk : Step QA R W k k' g₂ g₃)
    : Step P R W (.jp ⟨j, bn, ps, t, b⟩ k) (.jp ⟨j, bn, ps', t, b'⟩ k') g₁ g₃ := by
  obtain ⟨hrb, ⟨ts₁, hf₁, hp₁⟩, hs₁, hqb⟩ := hb
  obtain ⟨hrk, ⟨ts₂, hf₂, hp₂⟩, hs₂, hqk⟩ := hk
  refine ⟨
    .jp j bn ps ps' t hps hrb hrk,
    ⟨ts₁ ++ ts₂, hf₁.trans hf₂, ?_⟩,
    fun A hA h => ⟨hs₁ A hA h.1, hs₂ A hA h.2⟩,
    fun htc => QT.jp_borrow j bn t hps (hqb htc.2.1) (hqk htc.2.2)
  ⟩
  simp only [Code.binders, hps.fvarIds]
  grind

theorem Step.jp'
    {P : (FVarId → Prop) → Prop} {R : Resettable} {W : Tokens}
    {b b' k k' : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (j : FVarId) (bn : Name) {ps ps' : Array (Param .impure)} (t : Expr)
    (hps : Params.BorrowEq ps ps') (hk : Step QA R W k k' g₁ g₂) (hb : Step QA R W b b' g₂ g₃)
    : Step P R W (.jp ⟨j, bn, ps, t, b⟩ k) (.jp ⟨j, bn, ps', t, b'⟩ k') g₁ g₃ := by
  obtain ⟨hrb, ⟨ts₂, hf₂, hp₂⟩, hs₂, hqb⟩ := hb
  obtain ⟨hrk, ⟨ts₁, hf₁, hp₁⟩, hs₁, hqk⟩ := hk
  refine ⟨
    .jp j bn ps ps' t hps hrb hrk,
    ⟨ts₁ ++ ts₂, hf₁.trans hf₂, ?_⟩,
    fun A hA h => ⟨hs₂ A hA h.1, hs₁ A hA h.2⟩,
    fun htc => QT.jp_borrow j bn t hps (hqb htc.2.1) (hqk htc.2.2)
  ⟩
  simp only [Code.binders, hps.fvarIds]
  grind

theorem Step.reset
    {R : Resettable} {W : Tokens} {c c' : Code .impure} {g : NameGenerator}
    (bn : Name) (x : FVarId) (info : CtorInfo) (hx : R x info) (hi : info.isRef)
    (h : Step QA R (W.add ⟨g.curr⟩ info) c c' g.next g.next)
    : Step (QX x) R W c (.let ⟨⟨g.curr⟩, bn, ImpureType.tobject, .reset info.size x⟩ c') g g.next := by
  obtain ⟨hr, ⟨ts, hf, hp⟩, hs, hq⟩ := h
  have hts : ts = [] := by
    rcases ts with _ | ⟨t, ts⟩
    · rfl
    · obtain ⟨_, _, _, h⟩ := hf; obtain ⟨i, h₁, h₂, -⟩ := h t (by simp); omega
  subst hts
  refine ⟨.reset _ bn x info hx hi hr, ⟨[⟨g.curr⟩], Fresh.next g, ?_⟩, fun A hA h => ?_,
    fun htc => QT.reset (hq htc)⟩
  · simp only [Code.binders, List.append_nil] at hp ⊢
    exact (hp.cons _).trans (List.perm_append_singleton _ _).symm
  · refine ⟨fun n y _ hv => ?_, hs A hA h⟩
    cases hv
    exact ⟨info, hA _ _ hx, hi, rfl⟩

/-! ## Monadic helpers -/

/-- `Code.updateCont!_eq` as a theorem, so that it can be a `grind` lemma. -/
private theorem updateCont!_eq (c : Code .impure) (k' : Code .impure)
    : c.updateCont! k' = Ref.Code.updateCont c k' :=
  Code.updateCont!_eq c k'

attribute [local grind =] updateCont!_eq Ref.Code.updateCont
attribute [local grind ←] Step.refl Step.let Step.sset Step.uset

abbrev RAssn := Context → CompilerM.Context → CompilerM.State → Prop

@[spec]
theorem panic_reuse_spec
    {α : Type} [Inhabited α]
    (m d : String) (l c : Nat) (msg : String)
    {post : α → RAssn} {epost : Exception → Prop}
    : ⦃fun _ _ _ => False⦄ (panicWithPosWithDecl m d l c msg : ReuseM α) ⦃post; epost⦄ :=
  ⟨fun _ _ _ h => h.elim⟩

@[spec]
theorem mkFreshFVarId_reuse_spec {post : FVarId → RAssn} {epost : Exception → Prop}
    : ⦃fun r c s => post ⟨s.ngen.curr⟩ r c { s with ngen := s.ngen.next }⦄
      (mkFreshFVarId : ReuseM FVarId)
      ⦃post; epost⦄ := by
  vcgen [mkFreshFVarId, mkFreshId, getNGen, setNGen] with finish

@[spec]
theorem mayReuse_spec (c₁ c₂ : CtorInfo) {post : Bool → RAssn} {epost : Exception → Prop}
    : ⦃fun r c s => ∀ b, (b = true → SameLayout c₁ c₂) → post b r c s⦄
      mayReuse c₁ c₂
      ⦃post; epost⦄ := by
  vcgen [mayReuse]
  rename_i h
  apply h
  intro hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨hb.1.1.1.symm, hb.1.1.2.symm, hb.1.2.symm⟩

theorem Triple.of_pre
    {α : Type} {x : ReuseM α} {P P' : RAssn} {Q : α → RAssn} {E : Exception → Prop}
    (h : ⦃P'⦄ x ⦃Q; E⦄) (hp : ∀ r c s, P r c s → P' r c s)
    : ⦃P⦄ x ⦃Q; E⦄ :=
  ⟨fun r c s h' => h.le_wp r c s (hp r c s h')⟩

theorem chain_pairs {R : Resettable} {W : Tokens} {d : FVarId}
    : ∀ {alts : List (Alt .impure)} {ps : List (Alt .impure × Bool)} {g g' : NameGenerator},
      Chain
          (fun a p g g' => AltStep R W d a p.1 g g' ∧ g' = g ∧ (p.2 = false → p.1 = a))
          alts ps g g'
        → Chain (AltStep R W d) alts (ps.map Prod.fst) g g' ∧ g' = g
          ∧ ((ps.map Prod.snd).any id = false → ps.map Prod.fst = alts)
  | [], [], g, g', h => by cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
  | a :: as, p :: ps, g, g', h => by
    obtain ⟨g₁, ⟨ha, rfl, hb⟩, hs⟩ := h
    obtain ⟨hc, rfl, hb'⟩ := chain_pairs hs
    refine ⟨⟨_, ha, hc⟩, rfl, fun hany => ?_⟩
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff, id] at hany
    simp only [List.map_cons, hb hany.1, hb' hany.2]
  | [], _ :: _, _, _, h
  | _ :: _, [], _, _, h =>
    h.elim

/-! ## `S` -/

/-- The precondition of `S.go`: a `Step QA` without new binders, unchanged code if nothing changed. -/
def GoPre (R : Resettable) (W : Tokens) (c : Code .impure) (post : Code .impure × Bool → RAssn)
    : RAssn := fun r ctx s =>
  ∀ c' b s',
    Step QA R W c c' s.ngen s.ngen → (b = false → c' = c) → s'.ngen = s.ngen → post (c', b) r ctx s'

theorem S_go_spec (W : Tokens) (info : CtorInfo) (w : FVarId) (hw : W w info)
    : ∀ c : Code .impure,
      Code.NoRC c → ∀ (R : Resettable) post, ⦃GoPre R W c post⦄ S.go info w c ⦃post⦄ := by
  intro c
  induction c using S.go.induct with
  | case9 _ _ hne ih | case7 _ _ _ _ _ _ _ ih | case8 _ _ _ _ _ ih =>
    intro hrc R post
    have := ih hrc.2 R
    clear ih
    unfold GoPre at this ⊢
    rw [S.go]
    vcgen
    all_goals first | exact hne | assumption | skip
    rename_i h s' hst hb hng
    simp only [Code.updateCont!_eq, Ref.Code.updateCont]
    first
    | exact h _ _ _ (Step.let _ hst) (fun h0 => by rw [hb h0]) hng
    | exact h _ _ _ (Step.sset _ _ _ _ _ hst) (fun h0 => by rw [hb h0]) hng
    | exact h _ _ _ (Step.uset _ _ _ hst) (fun h0 => by rw [hb h0]) hng
  | case4 | case5 | case6 =>
    intro hrc R post
    unfold GoPre
    rw [S.go]
    vcgen with finish
  | case10 | case11 | case12 | case13 | case14 =>
    intro hrc; exact nomatch hrc.root
  | case1 fv bn ty info' ys hc k ih =>
    intro hrc R post
    have := ih hrc.2 R
    clear ih
    unfold GoPre at this ⊢
    rw [S.go]
    vcgen
    all_goals first | assumption | skip
    case vc1 =>
      rename_i h _ hl hb
      exact h _ _ _
        ⟨
          .reuse _ w info info' ys hw rfl (hl hb) (Code.RR.refl k hrc.2),
          ⟨[], Fresh.refl _, by simp only [List.append_nil]; exact List.Perm.refl _⟩,
          fun A _ h => (⟨fun _ _ _ hv => (by cases hv), h.2⟩ : Code.ResetsRef A (.let _ k)),
          fun _ => QT.reuse _ rfl _ _ k
        ⟩
        (by simp) rfl
    case vc2 =>
      rename_i h _ _ _ s' hst hb hng
      simp only [Code.updateCont!_eq, Ref.Code.updateCont]
      exact h _ _ _ (Step.let _ hst) (fun h0 => by rw [hb h0]) hng
  | case2 decl k ihv ihk =>
    intro hrc R post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := hrc.2
    have hv := ihv hrc'.1 R
    have hk := ihk hrc'.2 R
    clear ihv ihk
    unfold GoPre at hv hk ⊢
    rw [S.go]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    all_goals first | assumption | skip
    case vc1 =>
      rename_i h v' ch s₁ hst _ hng hch
      simp only [Code.updateFun!_eq, Ref.Code.updateFun, FunDecl.fvarId, FunDecl.binderName]
      exact h _ _ _ (Step.jp f bn t (Params.BorrowEq.refl ps) hst (Step.refl hrc'.2 _))
        (by simp [hch]) hng
    case vc2 =>
      rename_i h v' ch s₁ hst hb hng hch k' ch' s₂ hst' hb' hng'
      simp only [Code.updateCont!_eq, Ref.Code.updateCont]
      rw [hng] at hst'
      exact h _ _ _ (Step.jp f bn t (Params.BorrowEq.refl ps) (Step.refl hrc'.1 _) hst')
        (fun h0 => by rw [hb' h0])
        (hng'.trans hng)
  | case3 cs ih =>
    intro hrc R post
    rcases cs with ⟨tn, rt, d, alts⟩
    let P := fun (a : Alt .impure) (p : Alt .impure × Bool) (g g' : NameGenerator) =>
      AltStep R W d a p.1 g g' ∧ g' = g ∧ (p.2 = false → p.1 = a)
    unfold GoPre
    rw [S.go]
    refine Triple.bind _ _
      (fun ys r c s' =>
        Chain P alts.toList ys.toList s'.ngen s'.ngen
          ∧ ∀ c' b s'',
            Step QA R W (.cases ⟨tn, rt, d, alts⟩) c' s'.ngen s'.ngen
              → (b = false → c' = .cases ⟨tn, rt, d, alts⟩) → s''.ngen = s'.ngen
              → post (c', b) r c s'')
      (Triple.of_pre (Array.mapM_chainR _ _ (·.ngen) P _ _) fun _ _ _ h => ⟨?elem, ?pre⟩) ?rest
    case pre =>
      intro ys s' hch
      have hng := (chain_pairs hch).2.1
      rw [hng] at hch ⊢
      exact ⟨hch, h⟩
    case rest =>
      intro ys
      vcgen
      rename_i hch h
      obtain ⟨hc, -, hb⟩ := chain_pairs hch
      simp only [Code.updateAlts!_eq, Ref.Code.updateAlts, Cases.updateAlts, Array.fst_unzip,
        Array.snd_unzip]
      refine h _ _ _ (Step.cases (by simpa using hc)) (fun h0 => ?_) rfl
      have := hb (by simpa using h0)
      congr 2
      rcases alts with ⟨alts⟩
      rcases ys with ⟨ys⟩
      simpa using this
    case elem =>
      intro a ha post'
      have hrca := (Code.noRC_cases _).1 hrc a ha
      have iha := ih a ha hrca
      clear ih
      cases a with
      | alt _ _ _ h => nomatch h
      | ctorAlt i k _ | default k =>
        first | have := iha (R.add d i) | have := iha R
        unfold GoPre at this
        simp only [Alt.getCode] at this ⊢
        vcgen
        all_goals first | assumption | skip
        rename_i h k' b s' hst hb hng
        refine h _ _ ?_
        dsimp only [P]
        refine ⟨?_, hng, fun h0 => by simp [Alt.updateCode_eq, Ref.Alt.updateCode, hb h0]⟩
        simpa [Alt.updateCode_eq, Ref.Alt.updateCode, AltStep, hng] using
          hst.mono (fun _ _ => trivial) (Le.refl _) (Le.refl _)

/-- The precondition of a code transformation step: the result is a `Step P` from the input. -/
def SPre
    (P : (FVarId → Prop) → Prop) (R : Resettable) (W : Tokens) (c : Code .impure)
    (post : Code .impure → RAssn) : RAssn :=
  fun r ctx s => ∀ c' s', Step P R W c c' s.ngen s'.ngen → post c' r ctx s'

theorem S_spec
    (R : Resettable) (W : Tokens) (x : FVarId) (info : CtorInfo) (hx : R x info) (hi : info.isRef)
    (c : Code .impure) (hrc : Code.NoRC c) (post : Code .impure → RAssn)
    : ⦃SPre (QX x) R W c post⦄ S x info c ⦃post⦄ := by
  have hgo := fun w => S_go_spec (W.add w info) info w (Or.inl ⟨rfl, rfl⟩) c hrc R
  unfold GoPre at hgo
  unfold SPre
  rw [S]
  vcgen
  all_goals first | assumption | skip
  · grind [Step.reset]
  · rename_i h s₁ hst hb hng hch
    have hc := hb (by simpa using hch)
    subst hc
    exact h _ _ ⟨
      Code.RR.refl _ hrc,
      ⟨[], by rw [hng]; exact Fresh.nil (NGLe.next _), by simp⟩,
      fun _ _ h => h,
      fun _ => QT.refl _ _
    ⟩

/-! ## `D` -/

/-- Instructions that `classifyUse` classifies as `.other` only when they depend on `x`. -/
def NeedsDep (instr : CodeDecl .impure) : Prop :=
  (∃ decl, instr = .let decl ∧ LetValue.isAlloc decl.value = true)
    ∨ (∃ y i o z t, instr = .sset y i o z t) ∨ (∃ y i z, instr = .uset y i z)

theorem classifyUse_other
    (instr : CodeDecl .impure) (x : FVarId)
    {post : UseClassification → RAssn} {epost : Exception → Prop}
    : ⦃fun r c s => ∀ u, (u = .other → NeedsDep instr → instr.dependsOn {x} = true) → post u r c s⦄
      classifyUse instr x
      ⦃post; epost⦄ := by
  unfold classifyUse
  split
  next fv bn ty f args hh =>
    have hn : ¬ NeedsDep (.let ⟨fv, bn, ty, .fap f args hh⟩) := by
      rintro (⟨d, he, ha⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, he⟩) <;> cases he
      simp [LetValue.isAlloc] at ha
    refine Triple.of_pre (P' := fun r c s => ∀ u, post u r c s) ?_
      (fun r c s h u => h u fun _ h' => absurd h' hn)
    vcgen [getImpureSignature?] invariants
      · fun _ _ _ r c s => ∀ u, post u r c s
    all_goals simp_all
  next =>
    vcgen
    all_goals rename_i hp _; exact hp _ nofun
  next =>
    vcgen
    all_goals rename_i hp _; exact hp _ nofun
  next =>
    vcgen
    · rename_i hp hd; exact hp _ fun _ _ => hd
    · rename_i hp _; exact hp _ nofun

@[spec]
theorem classifyUse_spec
    (instr : CodeDecl .impure) (x : FVarId)
    {post : UseClassification → RAssn} {epost : Exception → Prop}
    : ⦃fun r c s => ∀ u, post u r c s⦄ classifyUse instr x ⦃post; epost⦄ :=
  Triple.of_pre (classifyUse_other instr x) fun _ _ _ h u _ => h u

theorem hasAnyFVar_of_hasFVar {e : Expr} (h : e.hasFVar = false) (p : FVarId → Bool)
    : e.hasAnyFVar p = false := by
  unfold Expr.hasAnyFVar Expr.hasAnyVar; simp [h]

theorem letDecl_dependsOn {decl : LetDecl .impure} (h : decl.type.hasFVar = false) (s : FVarIdSet)
    : (CodeDecl.let decl).dependsOn s = decl.value.dependsOn s := by
  simp only [CodeDecl.dependsOn, LetDecl.dependsOn, LetDecl.depOn, orM_app, typeDepOn,
    read_pure_app, hasAnyFVar_of_hasFVar h, LetValue.dependsOn]
  rfl

/-- `D` resets `x` right after `let decl` only where `Code.ResetsPlaced` allows it. -/
theorem placeOk_of_other
    {decl : LetDecl .impure} {x : FVarId}
    (ht : decl.type.hasFVar = false) (hcu : isCtorUsing (.let decl) x = false)
    (hd : NeedsDep (.let decl) → (CodeDecl.let decl).dependsOn {x} = true)
    : (∃ n y h, decl.value = .reset n y h) ∨ LetValue.PlaceOk decl.value x := by
  rcases decl with ⟨fv, bn, ty, v⟩
  have hd' := fun h => (letDecl_dependsOn (decl := ⟨fv, bn, ty, v⟩) ht {x}) ▸ hd h
  cases v
  case reset n y h => exact .inl ⟨_, _, _, rfl⟩
  case ctor i args h =>
    have := hd' (.inl ⟨_, rfl, rfl⟩)
    simp only [isCtorUsing, Arg.dependsOn] at hcu
    simp only [LetValue.dependsOn, letValueDepOn, anyM_app] at this
    rw [hcu] at this
    cases this
  case reuse w i u args h =>
    have := hd' (.inl ⟨_, rfl, rfl⟩)
    simp only [isCtorUsing, Arg.dependsOn] at hcu
    simp only [LetValue.dependsOn, letValueDepOn, anyM_app, orM_app, fvarDepOn, read_pure_app,
        contains_singleton]
      at this
    rw [hcu, Bool.or_false] at this
    exact .inr (eq_of_beq this).symm
  all_goals exact .inr trivial

theorem sset_dependsOn
    {x y z : FVarId} {i o : Nat} {ty : Expr} (h : (CodeDecl.sset y i o z ty).dependsOn {x} = true)
    : x = y ∨ x = z := by
  simp only [CodeDecl.dependsOn, contains_singleton, Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp Eq.symm Eq.symm

theorem uset_dependsOn {x y z : FVarId} {i : Nat} (h : (CodeDecl.uset y i z).dependsOn {x} = true)
    : x = y ∨ x = z := by
  simp only [CodeDecl.dependsOn, contains_singleton, Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp Eq.symm Eq.symm

theorem S_spec'
    (R : Resettable) (W : Tokens) (x : FVarId) (info : CtorInfo) (hx : R x info) (hi : info.isRef)
    (c : Code .impure) (post : Code .impure → RAssn)
    : ⦃fun r ctx s => Code.NoRC c ∧ SPre (QX x) R W c post r ctx s⦄ S x info c ⦃post⦄ :=
  ⟨fun r ctx s h => (S_spec R W x info hx hi c h.1 post).le_wp r ctx s h.2⟩

def DGoPre (R : Resettable) (W : Tokens) (c : Code .impure) (post : Code .impure × Bool → RAssn)
    : RAssn := fun r ctx s =>
  ∀ c' b s', Step QA R W c c' s.ngen s'.ngen → post (c', b) r ctx s'

theorem D_spec (W : Tokens) (x : FVarId) (info : CtorInfo) (hi : info.isRef)
    : ∀ c : Code .impure,
      Code.NoRC c
        → ∀ R : Resettable,
          R x info → ∀ post, ⦃SPre (QX x) R W c post⦄ D x info c ⦃post; fun _ => True⦄ := by
  apply D.induct x
    (motive1 := fun c =>
      Code.NoRC c
        → ∀ R : Resettable,
          R x info → ∀ post, ⦃DGoPre R W c post⦄ D.go x info c ⦃post; fun _ => True⦄)
  case case17 =>
    intro c ih hrc R hx post
    have := ih hrc R hx
    clear ih
    have hs := S_spec' R W x info hx hi
    unfold DGoPre at this
    unfold SPre at hs ⊢
    rw [D]
    vcgen
    all_goals first | assumption | skip
    · rename_i h s₁ hst _; exact h _ _ (hst.mono (fun _ _ => trivial) (Le.refl _) (Le.refl _))
    · rename_i hst _; exact hst.1.noRC_right
    · rename_i h s₁ hst _ c'' s₂ hst'; exact h _ _ (hst.transP (fun _ _ => trivial) hst')
  case case9 | case10 | case11 =>
    intros
    rename_i hrc R hx post
    unfold DGoPre
    rw [D.go]
    vcgen
    rename_i h _
    exact h _ _ _ (Step.refl hrc _)
  case case3 | case5 | case7 =>
    intros
    rename_i hcu hrc R hx post
    unfold DGoPre
    rw [D.go]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcu)]
    vcgen with finish
  case case4 | case6 | case8 =>
    intros
    rename_i hcu ih hrc R hx post
    have := ih hrc.2 R hx
    clear ih
    have hs := S_spec' R W x info hx hi
    unfold DGoPre at this ⊢
    unfold SPre at hs
    rw [D.go]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcu)]
    vcgen [-classifyUse_spec, classifyUse_other]
    all_goals first | assumption | skip
    all_goals
      first
      | exact ‹Step QA R W _ _ _ _›.1.noRC_right
      | (
          refine ‹∀ (c' : Code .impure) (b : Bool) (s' : CompilerM.State),
              Step QA R W _ c' _ s'.ngen → post (c', b) _ _ s'› _ _ _ ?_
          simp only [Code.updateCont!_eq, Ref.Code.updateCont]
          first
          | exact Step.let _ ‹Step QA R W _ _ _ _›
          | exact Step.sset _ _ _ _ _ ‹Step QA R W _ _ _ _›
          | exact Step.uset _ _ _ ‹Step QA R W _ _ _ _›
          | (
              have hst := Step.transP (fun _ _ => trivial)
                ‹Step QA R W _ _ _ _› ‹Step (QX x) R W _ _ _ _›
              have hcl := ‹_ = UseClassification.other → _› ‹_›
              first
              | exact Step.let_of _ hst fun ht =>
                  placeOk_of_other ht (Bool.eq_false_of_ne_true hcu) hcl
              | exact Step.sset_of _ _ _ _ _ hst
                  (sset_dependsOn (hcl (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))
              | exact Step.uset_of _ _ _ hst
                  (uset_dependsOn (hcl (.inr (.inr ⟨_, _, _, rfl⟩))))
            )
        )
  case case2 =>
    intro decl k ihk ihv hrc R hx post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := hrc.2
    have hv := ihv hrc'.1 R hx
    have hk := ihk hrc'.2 R hx
    clear ihv ihk
    unfold DGoPre at hv hk ⊢
    rw [D.go]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    all_goals first | assumption | skip
    rename_i h k' found s₁ hstk b' _ s₂ hstb
    simp only [Code.updateFun!_eq, Ref.Code.updateFun, FunDecl.fvarId, FunDecl.binderName]
    exact h _ _ _ (Step.jp' f bn t (Params.BorrowEq.refl ps) hstk hstb)
  case case1 =>
    intro cs ih hrc R hx post
    rcases cs with ⟨tn, rt, d, alts⟩
    have hm
        : ∀ post' : Array (Alt .impure) → RAssn,
          ⦃fun r c s =>
            ∀ ys s', Chain (AltStep R W d) alts.toList ys.toList s.ngen s'.ngen → post' ys r c s'⦄
          (Cases.mk tn rt d alts).alts.mapMonoM (·.mapCodeM (D x info))
          ⦃post'; fun _ => True⦄ := by
      intro post'
      rw [Array.mapMonoM_eq_mapM]
      refine ⟨fun r c s h =>
        (Array.mapM_chainR _ _ (·.ngen) (AltStep R W d) _ post').le_wp r c s ⟨?_, h⟩⟩
      intro a ha post''
      have hrca := (Code.noRC_cases _).1 hrc a ha
      have iha := ih a ha hrca
      rw [Alt.mapCodeM_eq]
      cases a with
      | alt _ _ _ h => nomatch h
      | ctorAlt i k _ | default k =>
        first | have := iha (R.add d i) (Or.inr hx) | have := iha R hx
        unfold SPre at this
        simp only [Alt.getCode] at this ⊢
        vcgen
        all_goals first | assumption | skip
        rename_i h k' s' hst
        exact h _ _ (by
          simpa [Alt.updateCode_eq, Ref.Alt.updateCode, AltStep] using
            hst.mono (fun _ hp => hp x) (Le.refl _) (Le.refl _))
    clear ih
    unfold DGoPre
    rw [D.go]
    vcgen
    all_goals first | assumption | skip
    · rename_i h _ _ s' hch
      simp only [Code.updateAlts!_eq, Ref.Code.updateAlts, Cases.updateAlts]
      exact h _ _ _ (Step.cases hch)
    · rename_i h _ _; exact h _ _ _ (Step.refl hrc _)
  case case12 | case13 | case14 | case15 | case16 =>
    intros; rename_i hrc _ _ _; exact nomatch hrc.root

theorem D_spec''
    (W : Tokens) (R : Resettable) (x : FVarId) (info : CtorInfo) (c : Code .impure)
    (post : Code .impure → RAssn)
    : ⦃fun r ctx s => (R x info ∧ info.isRef ∧ Code.NoRC c) ∧ SPre (QX x) R W c post r ctx s⦄
      D x info c
      ⦃post; fun _ => True⦄ :=
  ⟨fun r ctx s h => (D_spec W x info h.1.2.1 c h.1.2.2 R h.1.1 post).le_wp r ctx s h.2⟩

/-! ## `Code.insertResetReuse` -/

theorem insertResetReuse_spec (W : Tokens)
    : ∀ c : Code .impure,
      Code.NoRC c
        → ∀ (R : Resettable) post, ⦃SPre QA R W c post⦄ c.insertResetReuse ⦃post; fun _ => True⦄ := by
  intro c
  induction c using Code.insertResetReuse.induct with
  | case3 decl k ih | case4 _ _ _ k _ ih | case5 _ _ _ _ _ k _ ih =>
    intro hrc R post
    have := ih hrc.2 R
    clear ih
    unfold SPre at this ⊢
    rw [Code.insertResetReuse]
    vcgen with finish
  | case6 | case7 | case8 =>
    intros
    unfold SPre
    rw [Code.insertResetReuse]
    vcgen with finish
  | case9 | case10 | case11 | case12 | case13 =>
    intros; rename_i hrc _ _; exact nomatch hrc.root
  | case2 decl k ihv ihk =>
    intro hrc R post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := hrc.2
    have hv := ihv hrc'.1 R
    have hk := ihk hrc'.2 R
    clear ihv ihk
    unfold SPre at hv hk ⊢
    rw [Code.insertResetReuse]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    all_goals first | assumption | skip
    rename_i h s₁ hstb s₂ hstk
    simp only [Code.updateFun!_eq, Ref.Code.updateFun, FunDecl.fvarId, FunDecl.binderName]
    exact h _ _ (Step.jp f bn t (Params.BorrowEq.refl ps) hstb hstk)
  | case1 cs ih =>
    intro hrc R post
    rcases cs with ⟨tn, rt, d, alts⟩
    unfold SPre
    rw [Code.insertResetReuse]
    have hstep : ∀ (alreadyFound borrowed : Bool),
        ∀ a ∈ alts, ∀ post' : Alt .impure → RAssn,
          ⦃fun r c s => ∀ y s', AltStep R W d a y s.ngen s'.ngen → post' y r c s'⦄
          (do
            let alt ← a.mapCodeM (·.insertResetReuse)
            match alt with
            | .ctorAlt info k =>
              if info.isScalar || alreadyFound || borrowed then
                return alt
              else
                return alt.updateCode (← D d info k)
            | .default .. => return alt : ReuseM (Alt .impure))
          ⦃post'; fun _ => True⦄ := fun alreadyFound borrowed a ha post' => by
      have hrca := (Code.noRC_cases _).1 hrc a ha
      have iha := ih a ha hrca
      clear ih
      cases a with
      | alt _ _ _ h => nomatch h
      | ctorAlt i k _ | default k =>
        first
        | (have := iha (Resettable.add R d i); have hD := D_spec'' W (Resettable.add R d i))
        | (have := iha R; have hD := D_spec'' W R)
        clear iha
        unfold SPre at this hD
        rw [Alt.mapCodeM_eq]
        simp only [Alt.getCode] at this ⊢
        vcgen
        all_goals first | assumption | skip
        all_goals
          first
          | (
              exfalso
              have heq := ‹Alt.updateCode _ _ = _›
              simp [Alt.updateCode_eq, Ref.Alt.updateCode] at heq
              done
            )
          | skip
        all_goals
          try
            (
              have heq := ‹Alt.updateCode _ _ = _›
              simp only [Alt.updateCode_eq, Ref.Alt.updateCode, Alt.ctorAlt.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
            )
        all_goals
          first
          | exact Or.inl ⟨rfl, rfl⟩
          | (simp_all [CtorInfo.isScalar]; done)
          | exact ‹Step QA _ W _ _ _ _›.1.noRC_right
          | (
              refine ‹∀ (y : Alt .impure) (s' : CompilerM.State),
                  AltStep R W d _ y _ s'.ngen → post' y _ _ s'› _ _ ?_
              simp only [Alt.updateCode_eq, Ref.Alt.updateCode, AltStep]
              first
              | exact ⟨trivial,
                  (Step.transP (fun _ _ => trivial) ‹Step QA _ W _ _ _ _› ‹Step (QX d) _ W _ _ _ _›).mono
                    (fun _ hp => hp d) (Le.refl _) (Le.refl _)⟩
              | exact ⟨trivial,
                  ‹Step QA _ W _ _ _ _›.mono (fun _ _ => trivial) (Le.refl _) (Le.refl _)⟩
              | exact ‹Step QA _ W _ _ _ _›.mono (fun _ _ => trivial) (Le.refl _) (Le.refl _)
            )
    clear ih
    refine ⟨fun r c s h => ?_⟩
    simp only [Cases.alts, Cases.discr, ReaderT.wp_apply_eq, MonadReader.read, readThe,
      MonadReaderOf.read, ReaderT.read, MonadWithReader.withReader, MonadWithReaderOf.withReader,
      ReaderT.run, withTheReader, Bind.bind, Pure.pure, ReaderT.bind, ReaderT.pure,
      StateT.wp_apply_eq, Except.wp_apply_eq, StateT.run, StateT.bind, StateT.pure,
      Except.bind, Except.pure]
    split
    · trivial
    · rename_i v heq
      have hm := (Array.mapM_chainR (α := Alt .impure) (β := Alt .impure) _ (fun _ => True)
        (·.ngen) (AltStep R W d) alts
        (fun alts' _ c' s' => post ((Code.cases ⟨tn, rt, d, alts⟩).updateAlts! alts') r c' s')).le_wp
        { r with alreadyFound := r.alreadyFound.insert d } c s
        ⟨hstep (r.alreadyFound.contains d) (r.ownedness.getD d .bot == .borrow),
          fun alts' s' hch => by
            simp only [Code.updateAlts!_eq, Ref.Code.updateAlts, Cases.updateAlts]
            exact h _ _ (Step.cases hch)⟩
      simp only [ReaderT.wp_apply_eq, StateT.wp_apply_eq, Except.wp_apply_eq,
        ReaderT.run, StateT.run, Bind.bind, Pure.pure] at hm
      have hmap_eq : ∀ (f₁ f₂ : Alt .impure → ReuseM (Alt .impure)),
          (∀ a, f₁ a = f₂ a) →
          Array.mapM f₁ alts
            { alreadyFound := r.alreadyFound.insert d, relaxedReuse := r.relaxedReuse,
              ownedness := r.ownedness } c s =
          Array.mapM f₂ alts
            { alreadyFound := r.alreadyFound.insert d, relaxedReuse := r.relaxedReuse,
              ownedness := r.ownedness } c s := fun f₁ f₂ hf => by rw [funext hf]
      exact Eq.ndrec
        (motive := fun x =>
          pushExcept (fun y => post ((Code.cases ⟨tn, rt, d, alts⟩).updateAlts! y.fst) r c y.snd)
            (fun _ => True) x)
        hm
        ((hmap_eq _ _ fun a =>
          congrArg (ReaderT.bind (a.mapCodeM fun x => x.insertResetReuse)) (funext fun alt => by
            cases alt with
            | ctorAlt _ _ _ | default _ => rfl
            | alt _ _ _ hh => nomatch hh)).trans heq)

/-! ## `collectResets` and `Decl.insertResetReuseCore` -/

abbrev CAssn := Lean.PersistentHashSet FVarId → CompilerM.Context → CompilerM.State → Prop

@[spec]
theorem panic_collect_spec
    {α : Type} [Inhabited α]
    (m d : String) (l c : Nat) (msg : String)
    {post : α → CAssn} {epost : Exception → Prop}
    : ⦃fun _ _ _ => False⦄
      (panicWithPosWithDecl m d l c msg : StateT (Lean.PersistentHashSet FVarId) CompilerM α)
      ⦃post; epost⦄ :=
  ⟨fun _ _ _ h => h.elim⟩

mutual

theorem Code.ResetsIn.mono {P Q : FVarId → Prop} (h : ∀ y, P y → Q y)
    : ∀ c : Code .impure, Code.ResetsIn P c → Code.ResetsIn Q c
  | .let _ k, hr => ⟨fun n y hh hv => h y (hr.1 n y hh hv), Code.ResetsIn.mono h k hr.2⟩
  | .jp ⟨_, _, _, _, b⟩ k, hr => ⟨Code.ResetsIn.mono h b hr.1, Code.ResetsIn.mono h k hr.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hr => Alts.ResetsIn.mono h alts hr
  | .oset _ _ _ k _, hr
  | .uset _ _ _ k _, hr
  | .sset _ _ _ _ _ k _, hr
  | .setTag _ _ k _, hr
  | .inc _ _ _ _ k _, hr
  | .dec _ _ _ _ _ k _, hr
  | .del _ k _, hr =>
    Code.ResetsIn.mono h k hr
  | .jmp .., _
  | .return .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.ResetsIn.mono {P Q : FVarId → Prop} (h : ∀ y, P y → Q y)
    : ∀ alts : List (Alt .impure), Alts.ResetsIn P alts → Alts.ResetsIn Q alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, hr
  | .default k :: alts, hr
  | .alt _ _ k _ :: alts, hr =>
    ⟨Code.ResetsIn.mono h k hr.1, Alts.ResetsIn.mono h alts hr.2⟩

end

theorem Alts.resetsIn_iff (P : FVarId → Prop) (alts : List (Alt .impure))
    : Alts.ResetsIn P alts ↔ ∀ a ∈ alts, Code.ResetsIn P a.getCode := by
  induction alts with
  | nil => simp [Alts.ResetsIn]
  | cons a as ih => cases a <;> simp [Alts.ResetsIn, ih, Alt.getCode]

/--
`st'` is `st` extended by exactly the reset targets of `c`: it contains `st`, every reset target
of `c`, and no other variable.
-/
def CollectRel (c : Code .impure) (st st' : PersistentHashSet FVarId) : Prop :=
  (∀ y, st.contains y = true → st'.contains y = true)
    ∧ Code.ResetsIn (fun y => st'.contains y = true) c
    ∧ ∀ P, Code.ResetsIn P c → ∀ y, st'.contains y = true → st.contains y = true ∨ P y

theorem collect_forM_dead
    (xs : List (Alt .impure))
    (f : Alt .impure → StateT (Lean.PersistentHashSet FVarId) CompilerM PUnit)
    (hf : ∀ b ∈ xs, ∀ post : PUnit → CAssn,
      ⦃fun st ctx s => ∀ st', CollectRel b.getCode st st' → post () st' ctx s⦄ f b ⦃post⦄)
    : ∀ post : PUnit → CAssn,
      ⦃fun st ctx s =>
        ∀ st',
          (∀ y, st.contains y = true → st'.contains y = true)
            → (∀ a ∈ xs, Code.ResetsIn (fun y => st'.contains y = true) a.getCode)
            → (∀ P,
              (∀ a ∈ xs, Code.ResetsIn P a.getCode)
                → ∀ y, st'.contains y = true → st.contains y = true ∨ P y)
            → post () st' ctx s⦄
      xs.forM f
      ⦃post⦄ := by
  induction xs with
  | nil =>
    intro post
    simp only [List.forM]
    vcgen
    rename_i st _ _ h
    exact h st (fun _ h => h) (by simp) fun _ _ _ h => .inl h
  | cons a l ih =>
    intro post
    have ha := hf a (by simp)
    have hl := ih (fun b hb => hf b (by simp [hb]))
    clear ih hf
    simp only [List.forM]
    vcgen
    rename_i st _ _ h st₁ hr st₂ hm hrs hc
    refine h st₂ (fun y hy => hm y (hr.1 y hy)) ?_ ?_
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Code.ResetsIn.mono (fun y hy => hm y hy) _ hr.2.1
      · exact hrs b hb
    · intro P hP y hy
      rcases hc P (fun b hb => hP b (by simp [hb])) y hy with hy | hy
      · exact hr.2.2 P (hP a (by simp)) y hy
      · exact .inr hy

/-- `collectResets c` adds exactly the reset targets of `c` to its state set. -/
theorem collectResets_dead
    : ∀ c : Code .impure,
      Code.NoRC c
        → ∀ post : Unit → CAssn,
          ⦃fun st ctx s => ∀ st', CollectRel c st st' → post () st' ctx s⦄
          Decl.insertResetReuseCore.collectResets c
          ⦃post⦄ := by
  intro c
  induction c using Decl.insertResetReuseCore.collectResets.induct with
  | case1 decl k n var hv ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [Decl.insertResetReuseCore.collectResets]
    simp only [hv]
    vcgen
    rename_i st _ _ h st' hrel
    obtain ⟨hm, hr, hc⟩ := hrel
    have hins : ∀ y, (st.insert var).contains y = (y == var || st.contains y) :=
      PersistentHashSet.contains_insert_fvarId st var
    refine h st' ⟨fun y hy => hm y (by simp [hins, hy]), ⟨fun n' y _ hv' => ?_, hr⟩, ?_⟩
    · rw [hv] at hv'; cases hv'; exact hm var (by simp [hins])
    · intro P hP y hy
      rcases hc P hP.2 y hy with hy | hy
      · rw [hins] at hy
        simp only [Bool.or_eq_true, beq_iff_eq] at hy
        rcases hy with rfl | hy
        · exact .inr (hP.1 n y (by simp) hv)
        · exact .inl hy
      · exact .inr hy
  | case2 decl k hne ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [Decl.insertResetReuseCore.collectResets]
    vcgen
    · rename_i hv _ _; exact absurd hv (hne _ _)
    · rename_i st _ _ h _ _ _ st' hrel
      obtain ⟨hm, hr, hc⟩ := hrel
      exact h st' ⟨hm, ⟨fun n y _ hv => absurd hv (hne n y), hr⟩, fun P hP => hc P hP.2⟩
  | case3 _ _ _ k _ ih | case4 _ _ _ _ _ k _ ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [Decl.insertResetReuseCore.collectResets]
    vcgen
    rename_i st _ _ h st' hrel
    obtain ⟨hm, hr, hc⟩ := hrel
    exact h st' ⟨hm, hr, hc⟩
  | case5 decl k ihv ihk =>
    intro hrc post
    have hv := ihv ((Code.noRC_jp _ _).1 hrc).1
    have hk := ihk ((Code.noRC_jp _ _).1 hrc).2
    clear ihv ihk
    rcases decl with ⟨j, bn, ps, t, b⟩
    rw [Decl.insertResetReuseCore.collectResets]
    vcgen
    rename_i st _ _ h st₁ h₁ st₂ h₂
    obtain ⟨hm₁, hr₁, hc₁⟩ := h₁
    obtain ⟨hm₂, hr₂, hc₂⟩ := h₂
    refine h st₂ ⟨
      fun y hy => hm₂ y (hm₁ y hy),
      ⟨Code.ResetsIn.mono (fun y hy => hm₂ y hy) _ hr₁, hr₂⟩,
      fun P hP y hy => ?_
    ⟩
    rcases hc₂ P hP.2 y hy with hy | hy
    · exact hc₁ P hP.1 y hy
    · exact .inr hy
  | case6 cs ih =>
    intro hrc post
    rw [Decl.insertResetReuseCore.collectResets]
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    simp only [Cases.alts]
    rw [List.forM_toArray' alts _ rfl]
    refine ⟨fun st ctx s h =>
      (collect_forM_dead alts _ (fun a ha => ?_) post).le_wp st ctx s fun st' hm hr hc =>
        h st' ⟨hm, (Alts.resetsIn_iff _ _).2 hr, fun P hP => hc P ((Alts.resetsIn_iff _ _).1 hP)⟩⟩
    have ha' : a ∈ (Cases.mk tn rt d ⟨alts⟩).alts := by simpa [Cases.alts] using ha
    exact ih a ha' ((Code.noRC_cases _).1 hrc a ha')
  | case7 | case8 | case9 =>
    intros
    rw [Decl.insertResetReuseCore.collectResets]
    vcgen
    rename_i st _ _ h
    exact h st ⟨fun _ h => h, trivial, fun _ _ _ h => .inl h⟩
  | case10 | case11 | case12 | case13 | case14 => intros; rename_i hrc _; exact nomatch hrc.root

/-- Corollary of `collectResets_dead`: `collectResets` terminates without modifying `CompilerM` state. -/
theorem collectResets_spec (c : Code .impure) (hrc : Code.NoRC c) (post : Unit → CAssn)
    : ⦃fun _ ctx s => ∀ st', post () st' ctx s⦄ Decl.insertResetReuseCore.collectResets c ⦃post⦄ :=
  ⟨fun st ctx s h => (collectResets_dead c hrc post).le_wp st ctx s fun st' _ => h st'⟩

/-- The relation of declaration bodies established by the steps of the pass. -/
def DVal (g g' : NameGenerator) : DeclValue .impure → DeclValue .impure → Prop
  | .code c, .code c' => Step QA (fun _ _ => False) (fun _ _ => False) c c' g g'
  | .extern e, .extern e' => e' = e
  | _, _ => False

/-- The relation of declarations established by the steps of the pass. -/
def DStep (d d' : Decl .impure) (g g' : NameGenerator) : Prop :=
  d' = { d with params := d'.params, value := d'.value } ∧ Params.BorrowEq d.params d'.params
    ∧ NGLe g g' ∧ DVal g g' d.value d'.value

/-- The body of `decl` satisfies the static requirements of the transformation. -/
def BodyOk (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.NoRC c
  | .extern .. => True

theorem DStep.of_code
    {d : Decl .impure} {c c' : Code .impure} {g g' : NameGenerator}
    (hv : d.value = .code c) (hst : Step QA (fun _ _ => False) (fun _ _ => False) c c' g g')
    : DStep d { d with value := .code c' } g g' := by
  refine ⟨rfl, Params.BorrowEq.refl _, ?_, ?_⟩
  · obtain ⟨_, ⟨ts, hf, _⟩, _⟩ := hst; exact Fresh.ngle hf
  · simp only [hv, DVal]; exact hst

theorem DStep.of_extern
    {d : Decl .impure} {e : ExternAttrData} {g : NameGenerator} (hv : d.value = .extern e)
    : DStep d { d with value := .extern e } g g := by
  refine ⟨rfl, Params.BorrowEq.refl _, NGLe.refl g, ?_⟩
  simp only [hv, DVal]

theorem core_spec (decl : Decl .impure) (hb : BodyOk decl) (post : Decl .impure → RAssn)
    : ⦃fun r ctx s => ∀ d' s', DStep decl d' s.ngen s'.ngen → post d' r ctx s'⦄
      decl.insertResetReuseCore
      ⦃post; fun _ => True⦄ := by
  unfold Decl.insertResetReuseCore BodyOk at *
  rcases hv : decl.value with c | e
  · rw [hv] at hb
    have hc := insertResetReuse_spec (fun _ _ => False) c hb (fun _ _ => False)
    have hcol
        : ∀ post : Unit × Lean.PersistentHashSet FVarId → CompilerM.Assn,
          ⦃fun ctx s => ∀ p, post p ctx s⦄
          (Decl.insertResetReuseCore.collectResets c ∅ : CompilerM _)
          ⦃post⦄ := fun post =>
      ⟨fun ctx s h =>
        (StateTCompilerM.run_triple _ ∅ (collectResets_spec c hb (fun u st => post (u, st)))).le_wp
          ctx s (fun st' => h _)⟩
    unfold SPre at hc
    rw [DeclValue.mapCodeM_code]
    vcgen [Spec.withReader_ReaderT]
    all_goals first | assumption | skip
    all_goals
      exact ‹∀ (d' : Decl .impure) (s' : CompilerM.State), DStep _ d' _ s'.ngen → post d' _ _ s'› _
        _ (DStep.of_code hv ‹_›)
  · rw [DeclValue.mapCodeM_extern]
    vcgen
    rename_i h
    exact h _ _ (DStep.of_extern hv)

/-! ## `Decl.applyOwnedness` -/

def ParamStep (p p' : Param .impure) (g g' : NameGenerator) : Prop := Param.BorrowEq p p' ∧ g' = g

theorem Chain.paramStep
    : ∀ {ps ps' : List (Param .impure)} {g g' : NameGenerator},
      Chain ParamStep ps ps' g g' → AlphaEqv.ListRel Param.BorrowEq ps ps' ∧ g' = g
  | [], [], _, _, h => ⟨trivial, h⟩
  | _ :: _, _ :: _, _, _, ⟨_, ⟨hp, rfl⟩, h⟩ => by
    obtain ⟨hr, rfl⟩ := Chain.paramStep h
    exact ⟨⟨hp, hr⟩, rfl⟩
  | [], _ :: _, _, _, h
  | _ :: _, [], _, _, h =>
    h.elim

private theorem updateParams_spec
    (values : Std.HashMap FVarId Ownedness) (ps : Array (Param .impure))
    (post : Array (Param .impure) → CompilerM.Assn)
    : ⦃fun c s => ∀ ps' s', Params.BorrowEq ps ps' → s'.ngen = s.ngen → post ps' c s'⦄
      Decl.applyOwnedness.updateParams values ps
      ⦃post⦄ := by
  unfold Decl.applyOwnedness.updateParams
  have hstep : ∀ p ∈ ps, ∀ post' : Param .impure → CompilerM.Assn,
      ⦃fun c s => ∀ y s', ParamStep p y s.ngen s'.ngen → post' y c s'⦄
      (match values[p.fvarId]!.toBorrow with
      | none => pure p
      | some borrow => p.updateBorrow borrow : CompilerM (Param .impure))
      ⦃post'⦄ := fun p _ post' => by
    split
    · vcgen
      rename_i h
      exact h _ _ ⟨rfl, rfl⟩
    · vcgen
      · rename_i h _; exact h _ _ ⟨by cases p; rfl, rfl⟩
      · rename_i h _; exact h _ _ ⟨rfl, rfl⟩
  exact ⟨fun c s h =>
    (Array.mapM_chainC (α := Param .impure) (β := Param .impure)
      (fun p =>
        match values[p.fvarId]!.toBorrow with
        | none => pure p
        | some borrow => p.updateBorrow borrow)
      ⊥ (·.ngen) ParamStep ps post).le_wp c s
      ⟨hstep, fun ps' s' hch => let ⟨hr, hng⟩ := Chain.paramStep hch; h ps' s' hr hng⟩⟩

private theorem Chain.eq_ngen {α β : Type} {P : α → β → NameGenerator → NameGenerator → Prop}
    : ∀ {l₁ : List α} {l₂ : List β} {g g' : NameGenerator},
      Chain (fun a b g₁ g₂ => P a b g₁ g₂ ∧ g₂ = g₁) l₁ l₂ g g' → Chain P l₁ l₂ g g' ∧ g' = g
  | [], [], _, _, h => ⟨h, h⟩
  | _ :: _, _ :: _, _, _, ⟨_, ⟨ha, rfl⟩, hr⟩ =>
    let ⟨hc, hg⟩ := Chain.eq_ngen hr; ⟨⟨_, ha, hc⟩, hg⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => h.elim

private theorem goCode_spec (values : Std.HashMap FVarId Ownedness)
    : ∀ c : Code .impure,
      Code.NoRC c
        → ∀ post : Code .impure → CompilerM.Assn,
          ⦃fun ctx s =>
            ∀ c' s',
              Step QA (fun _ _ => False) (fun _ _ => False) c c' s.ngen s.ngen
                → s'.ngen = s.ngen → post c' ctx s'⦄
          Decl.applyOwnedness.goCode values c
          ⦃post⦄ := by
  intro c
  induction c using Decl.applyOwnedness.goCode.induct with
  | case3 decl k ih | case4 _ _ _ k _ ih | case5 _ _ _ _ _ k _ ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [Decl.applyOwnedness.goCode]
    vcgen with finish
  | case6 | case7 | case8 =>
    intros
    rw [Decl.applyOwnedness.goCode]
    vcgen with finish
  | case9 | case10 | case11 | case12 | case13 =>
    intros; rename_i hrc _; exact nomatch hrc.root
  | case1 decl k ihv ihk =>
    intro hrc post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := hrc.2
    have hv := ihv hrc'.1
    have hk := ihk hrc'.2
    have hps := updateParams_spec values ps
    clear ihv ihk
    rw [Decl.applyOwnedness.goCode]
    simp only [FunDecl.value, FunDecl.params, FunDecl.type]
    vcgen
    all_goals first | assumption | skip
    rename_i h s₁ hps' hng₁ _ s₂ hstb hng₂ _ s₃ hstk hng₃
    rw [hng₁] at hstb hng₂
    rw [hng₂] at hstk hng₃
    simp only [Code.updateFun!_eq, Ref.Code.updateFun, FunDecl.fvarId, FunDecl.binderName]
    exact h _ _ (Step.jp f bn t hps' hstb hstk) hng₃
  | case2 cs ih =>
    intro hrc post
    rcases cs with ⟨tn, rt, d, alts⟩
    rw [Decl.applyOwnedness.goCode, Array.mapMonoM_eq_mapM]
    have hstep : ∀ a ∈ alts, ∀ post' : Alt .impure → CompilerM.Assn,
        ⦃fun c s => ∀ y s',
          (AltStep (fun _ _ => False) (fun _ _ => False) d a y s.ngen s'.ngen ∧ s'.ngen = s.ngen)
            → post' y c s'⦄
        (a.mapCodeM (Decl.applyOwnedness.goCode values))
        ⦃post'⦄ := fun a ha post' => by
      have hrca := (Code.noRC_cases _).1 hrc a ha
      have iha := ih a ha hrca
      clear ih
      rw [Alt.mapCodeM_eq]
      cases a with
      | ctorAlt | default =>
        simp only [Alt.getCode] at iha ⊢
        vcgen
        all_goals first | assumption | skip
        rename_i h k' s' hst hng
        refine h _ _ ⟨?_, hng⟩
        simp only [Alt.updateCode_eq, Ref.Alt.updateCode, AltStep, hng]
        first
        | exact ⟨trivial, hst.mono (fun _ _ => trivial) (fun _ _ h => h.elim) (Le.refl _)⟩
        | exact hst.mono (fun _ _ => trivial) (Le.refl _) (Le.refl _)
      | alt _ _ _ h => nomatch h
    clear ih
    have hm : ∀ post' : Array (Alt .impure) → CompilerM.Assn,
        ⦃fun c s => ∀ ys s',
          Chain (fun a b g g' => AltStep (fun _ _ => False) (fun _ _ => False) d a b g g' ∧ g' = g)
            alts.toList ys.toList s.ngen s'.ngen → post' ys c s'⦄
        alts.mapM (·.mapCodeM (Decl.applyOwnedness.goCode values))
        ⦃post'⦄ := fun post' =>
      ⟨fun c s h => (Array.mapM_chainC (·.mapCodeM (Decl.applyOwnedness.goCode values))
        ⊥ (·.ngen)
        (fun a b g g' => AltStep (fun _ _ => False) (fun _ _ => False) d a b g g' ∧ g' = g)
        alts post').le_wp c s ⟨hstep, h⟩⟩
    simp only [Cases.alts]
    vcgen [hm]
    rename_i h alts' s' hch
    obtain ⟨hch', hng⟩ := Chain.eq_ngen hch
    simp only [Code.updateAlts!_eq, Ref.Code.updateAlts, Cases.updateAlts]
    exact h _ _ (Step.cases (hng ▸ hch')) hng

theorem applyOwnedness_spec
    (decl : Decl .impure)
    (values : Std.HashMap FVarId Ownedness) (hb : BodyOk decl)
    (post : Decl .impure → CompilerM.Assn)
    : ⦃fun c s => ∀ d' s', DStep decl d' s.ngen s'.ngen → post d' c s'⦄
      decl.applyOwnedness values
      ⦃post⦄ := by
  unfold Decl.applyOwnedness BodyOk at *
  rcases hv : decl.value with c | e
  · rw [hv] at hb
    have hps := updateParams_spec values decl.params
    have hc := goCode_spec values c hb
    vcgen
    rename_i h s₁ hps' hng₁ s₂ hst hng₂
    have hng : s₂.ngen = _ := hng₂.trans hng₁
    refine h _ _ ⟨rfl, hps', hng ▸ NGLe.refl _, ?_⟩
    simp only [hv, DVal]; rw [hng, ← hng₁]; exact hst
  · vcgen
    rename_i h
    exact h _ _ ⟨rfl, Params.BorrowEq.refl _, NGLe.refl _, by simp only [hv, DVal]⟩

/-! ## Declarations -/

theorem DVal.trans {g₁ g₂ g₃ : NameGenerator}
    : ∀ {v₁ v₂ v₃ : DeclValue .impure}, DVal g₁ g₂ v₁ v₂ → DVal g₂ g₃ v₂ v₃ → DVal g₁ g₃ v₁ v₃
  | .code _, .code _, .code _, h₁, h₂ => Step.trans h₁ h₂
  | .extern _, .extern _, .extern _, h₁, h₂ => Eq.trans h₂ h₁
  | .code _, .extern _, _, h, _
  | .extern _, .code _, _, h, _ =>
    h.elim
  | .code _, .code _, .extern _, _, h
  | .extern _, .extern _, .code _, _, h =>
    h.elim

theorem DStep.trans
    {d₁ d₂ d₃ : Decl .impure} {g₁ g₂ g₃ : NameGenerator}
    (h₁ : DStep d₁ d₂ g₁ g₂) (h₂ : DStep d₂ d₃ g₂ g₃)
    : DStep d₁ d₃ g₁ g₃ := by
  obtain ⟨he₁, hp₁, hg₁, hv₁⟩ := h₁
  obtain ⟨he₂, hp₂, hg₂, hv₂⟩ := h₂
  refine ⟨?_, hp₁.trans hp₂, hg₁.trans hg₂, hv₁.trans hv₂⟩
  rw [he₂, he₁]

theorem BodyOk.of_dval
    : ∀ {v v' : DeclValue .impure} {g g' : NameGenerator},
      (match v with
          | .code c => Code.NoRC c
          | .extern .. => True)
        → DVal g g' v v'
        → (match v' with
          | .code c => Code.NoRC c
          | .extern .. => True)
  | .code _, .code _, _, _, _, hst => hst.1.noRC_right
  | .extern _, .extern _, _, _, _, _ => trivial
  | .code _, .extern _, _, _, _, h
  | .extern _, .code _, _, _, _, h =>
    h.elim

theorem BodyOk.of_dstep
    {d d' : Decl .impure} {g g' : NameGenerator} (hb : BodyOk d) (h : DStep d d' g g')
    : BodyOk d' :=
  BodyOk.of_dval hb h.2.2.2

theorem paramIds_eq_of_borrowEq {d d' : Decl .impure} (h : Params.BorrowEq d.params d'.params)
    : Decl.paramIds d' = Decl.paramIds d :=
  h.fvarIds

theorem dval_rr {g g' : NameGenerator}
    : ∀ {v v' : DeclValue .impure}, DVal g g' v v' → DeclValue.RR v v'
  | .code _, .code _, h => h.1
  | .extern _, .extern _, h => h
  | .code _, .extern _, h
  | .extern _, .code _, h =>
    h.elim

theorem dval_unique {g g' : NameGenerator} {ps : List FVarId}
    : ∀ {v v' : DeclValue .impure},
      DVal g g' v v'
        → (match v with
          | .code c => (ps ++ Code.binders c).Nodup
          | .extern .. => ps.Nodup)
        → (∀ x
            ∈ ps ++ (match v with
              | .code c => Code.binders c
              | .extern .. => []),
          ∀ i,
            g.idx ≤ i → x ≠ ⟨.num g.namePrefix i⟩)
        → (match v' with
          | .code c => (ps ++ Code.binders c).Nodup
          | .extern .. => ps.Nodup)
  | .code c, .code c', hst, hu, hng => by
    obtain ⟨-, ⟨ts, hf, hperm⟩, -⟩ := hst
    have hnd : (ps ++ Code.binders c ++ ts).Nodup := by
      rw [List.nodup_append]
      refine ⟨hu, hf.2.2.1, ?_⟩
      intro x hx y hy hxy
      subst hxy
      obtain ⟨i, hi, -, rfl⟩ := hf.2.2.2 x hy
      exact hng _ hx i hi rfl
    rw [List.append_assoc] at hnd
    exact ((hperm.append_left _).nodup_iff).2 hnd
  | .extern _, .extern _, _, hu, _ =>
    hu
  | .code _, .extern _, h, _, _
  | .extern _, .code _, h, _, _ =>
    h.elim

/-- The relation established by the steps implies `Rel`, given unique binders and fresh names. -/
theorem rel_of_dstep
    {d d' : Decl .impure} {g g' : NameGenerator}
    (hwf : Decl.WF d) (hng : NGenFresh g d) (h : DStep d d' g g')
    : Rel d d' := by
  obtain ⟨he, hp, -, hv⟩ := h
  refine ⟨he, hp, dval_rr hv, ?_⟩
  have hu := hwf.uniqueBinders
  unfold Decl.UniqueBinders at hu ⊢
  unfold NGenFresh Decl.vars at hng
  rw [paramIds_eq_of_borrowEq hp]
  exact dval_unique hv hu hng

theorem DStep.refl {d : Decl .impure} (hb : BodyOk d) (g : NameGenerator) : DStep d d g g := by
  refine ⟨rfl, Params.BorrowEq.refl _, NGLe.refl g, ?_⟩
  unfold BodyOk at hb
  unfold DVal
  split at hb
  · rename_i hv; simp only [hv]; exact Step.refl hb g
  · rename_i hv; simp only [hv]

theorem decl_spec
    (decl : Decl .impure) (hb : BodyOk decl) (hpre : Decl.PreRC decl)
    (post : Decl .impure → CompilerM.Assn)
    : ⦃fun c s => ∀ d' s', DStep decl d' s.ngen s'.ngen → post d' c s'⦄
      LCNF.Decl.insertResetReuse decl
      ⦃post; fun _ => True⦄ := by
  have happ := fun values post => applyOwnedness_spec decl values hb post
  have hcore
      : ∀ (d : Decl .impure) (ctx : Context) (post : Decl .impure → CompilerM.Assn),
        ⦃fun c s => BodyOk d ∧ ∀ d' s', DStep d d' s.ngen s'.ngen → post d' c s'⦄
        (Decl.insertResetReuseCore d ctx : CompilerM _)
        ⦃post; fun _ => True⦄ := fun d ctx post =>
    ⟨fun c s h => (readerT_run_triple _ ctx (core_spec d h.1 fun d' _ => post d')).le_wp c s h.2⟩
  unfold LCNF.Decl.insertResetReuse
  vcgen
  all_goals first | assumption | skip
  · rename_i h₁; exact hb.of_dstep h₁
  · rename_i h₁ _ h₂; exact (hb.of_dstep h₁).of_dstep h₂
  · rename_i h _ _ _ h₁ _ h₂ _ _ h₃
    exact h _ _ ((h₁.trans h₂).trans h₃)
  · rename_i h _; exact h _ _ (DStep.refl hb _)

theorem BodyOk.of_pre {d : Decl .impure} (hpre : Decl.PreRC d) : BodyOk d := by
  have := Decl.preRC_iff.1 hpre
  grind [BodyOk]

/-! ## The specifications -/

theorem Code.resetsRef_of_letValuesNoMemory {A : Resettable}
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.ResetsRef A c
  | .let decl k, h => ⟨
    fun _ _ _ hv => by have : LetValue.NoMemory decl.value := h.1; rw [hv] at this; exact this.elim,
    Code.resetsRef_of_letValuesNoMemory h.2
  ⟩
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨Code.resetsRef_of_letValuesNoMemory (c := b) h.2.1, Code.resetsRef_of_letValuesNoMemory h.2.2⟩
  | .cases cs, h => by
    refine (Code.resetsRef_cases cs).2 fun a ha => ?_
    have hp := (Code.letValuesNoMemory_cases cs).1 h a ha
    have ih := fun A => Code.resetsRef_of_letValuesNoMemory (A := A) hp
    cases a with
    | ctorAlt => exact ih _
    | default => exact ih _
    | alt _ _ _ h => nomatch h
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h =>
    Code.resetsRef_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial
termination_by c => sizeOf c

theorem resetsRef_of_dstep
    {d d' : Decl .impure} {g g' : NameGenerator} (hpre : Decl.PreRC d) (h : DStep d d' g g')
    : Decl.ResetsRef d' := by
  obtain ⟨-, -, -, hv⟩ := h
  rw [Decl.preRC_iff] at hpre
  unfold Decl.ResetsRef
  rcases hv₁ : d.value with c | e <;> rcases hv₂ : d'.value with c' | e' <;> rw [hv₁, hv₂] at hv
    <;> simp only [DVal] at hv
  · rw [hv₁] at hpre
    exact hv.2.2.1 _ (Le.refl _) (Code.resetsRef_of_letValuesNoMemory hpre.2)
  all_goals first | exact hv.elim | trivial

theorem resetsPlaced_of_dstep
    {d d' : Decl .impure} {g g' : NameGenerator} (hpre : Decl.PreRC d) (h : DStep d d' g g')
    (htc : Decl.TypesClosed d) : Decl.ResetsPlaced d' := by
  obtain ⟨-, -, -, hv⟩ := h
  rw [Decl.preRC_iff] at hpre
  unfold Decl.ResetsPlaced
  rcases hv₁ : d.value with c | e <;> rcases hv₂ : d'.value with c' | e' <;> rw [hv₁, hv₂] at hv
    <;> simp only [DVal] at hv
  · rw [hv₁] at hpre
    exact (hv.2.2.2 (htc.code hv₁)).rp _ trivial
      (Code.resetsPlaced_of_resetsIn_bot (Code.resetsIn_bot_of_letValuesNoMemory hpre.2))
  all_goals first | exact hv.elim | trivial

/--
`Rel`, together with `Decl.ResetsRef` and (when the input has closed types) `Decl.ResetsPlaced`.
-/
def RelR (d d' : Decl .impure) : Prop :=
  Rel d d' ∧ Decl.ResetsRef d' ∧ (Decl.TypesClosed d → Decl.ResetsPlaced d')

theorem pass_list_spec (g₀ : NameGenerator)
    : ∀ ds : List (Decl .impure),
      (∀ d ∈ ds, Decl.WF d ∧ Decl.PreRC d ∧ NGenFresh g₀ d)
        → ∀ post : List (Decl .impure) → CompilerM.Assn,
          ⦃fun c s =>
            NGLe g₀ s.ngen
              ∧ ∀ ds' s', AlphaEqv.ListRel RelR ds ds' → NGLe g₀ s'.ngen → post ds' c s'⦄
          ds.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.insertResetReuse decl)
          ⦃post; fun _ => True⦄
  | [], _, post => by
    rw [List.mapM_nil]
    vcgen with finish
  | d :: ds, hds, post => by
    obtain ⟨hwf, hpre, hng⟩ := hds d (by simp)
    have hd := fun post => decl_spec d (BodyOk.of_pre hpre) hpre post
    have hrest := pass_list_spec g₀ ds (fun d' hd' => hds d' (by simp [hd']))
    rw [List.mapM_cons]
    vcgen
    all_goals first | assumption | skip
    · rename_i hg _ _ _ h₁; exact hg.trans h₁.2.2.1
    · rename_i hg h _ _ h₁ _ _ hr hg'
      exact h _ _
        ⟨⟨rel_of_dstep hwf (NGenFresh.mono hng hg) h₁, resetsRef_of_dstep hpre h₁,
          resetsPlaced_of_dstep hpre h₁⟩, hr⟩
        hg'

theorem pass_array_spec
    (g₀ : NameGenerator) (decls : Array (Decl .impure))
    (hds : ∀ d ∈ decls, Decl.WF d ∧ Decl.PreRC d ∧ NGenFresh g₀ d)
    (post : Array (Decl .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      NGLe g₀ s.ngen ∧ ∀ ds' s', AlphaEqv.ListRel RelR decls.toList ds'.toList → post ds' c s'⦄
      decls.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.insertResetReuse decl)
      ⦃post; fun _ => True⦄ := by
  have :=
    pass_list_spec g₀ decls.toList
      (fun d hd => hds d (Array.mem_toList_iff.1 hd))
      (fun ds => post ds.toArray)
  rw [Array.mapM_eq_mapM_toList]
  vcgen with finish

/--
A successful run of `insertResetReuse` relates each well-formed pre-RC input declaration to its
output by `RelR`.
-/
theorem passSpecR
    (decls : Array (Decl .impure)) (hwf : Decls.WF decls) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    : ⦃fun _ s => ∀ decl ∈ decls, Pre decl s⦄
      insertResetReuse.run decls
      ⦃fun r _ _ => AlphaEqv.ListRel RelR decls.toList r.toList; fun _ => True⦄ := by
  unfold LCNF.insertResetReuse
  rw [Pass.mkPerDeclaration_run]
  refine ⟨fun c s h => ?_⟩
  refine (pass_array_spec s.ngen decls
      (fun d hd => ?_)
      (fun r _ _ => AlphaEqv.ListRel RelR decls.toList r.toList)).le_wp c s
    ⟨NGLe.refl _, fun _ _ hr => hr⟩
  exact ⟨hwf.decls d hd, hpre d hd, h d hd⟩

/-- A successful run of `insertResetReuse` relates each well-formed pre-RC input declaration to its output. -/
theorem passSpec : PassSpec := fun decls hwf hpre =>
  CompilerM.Triple.mono_post (passSpecR decls hwf hpre) fun _ _ _ h =>
    AlphaEqv.ListRel.imp (fun _ _ h => h.1) h

/-- A successful run of `insertResetReuse` on well-formed pre-RC input relates its input to its output by `Rel`. -/
theorem resetReuse_run_rel
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : insertResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.PreRC decl) (hs : ∀ decl ∈ decls, Pre decl s)
    : AlphaEqv.ListRel Rel decls.toList decls'.toList := by
  have := CompilerM.triple_iff.1 (passSpec decls hwf hpre) ctx s hs
  rw [h] at this
  exact this

/-- The outputs of a successful run of `insertResetReuse` satisfy `Decl.ResetsPlaced`. -/
theorem insertResetReuse_run_placed
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : insertResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (htc : ∀ decl ∈ decls, Decl.TypesClosed decl) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    (hs : ∀ decl ∈ decls, Pre decl s)
    : ∀ d' ∈ decls', Decl.ResetsPlaced d' := by
  have hrel := CompilerM.triple_iff.1 (passSpecR decls hwf hpre) ctx s hs
  rw [h] at hrel
  intro d' hd'
  obtain ⟨d, hd, -, -, hpl⟩ := hrel.exists_of_mem_array hd'
  exact hpl (htc d hd)

end Lean.Compiler.LCNF.ResetReuseSpec
