module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedCases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Consume
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Typed
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Conv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Pass
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Verif.VerifiedLcnfImpure.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic
import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Frame
import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Ctx

/-!
The case of the typing proof of the output of `expandResetReuse` for a `reset`, together with the
suffix in front of it whose `inc`s of projections of the reset object lose one count. In the output,
such a projection `z` holds one reference less than in the input and is kept alive by the object
(`pin`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem Classical

/-! ## Erased projections -/

variable {Ei : FVarId → Option VarInfo} {Γ : RcCtx} {y p : FVarId} {i : VarInfo}

/--
The output context in which the erased projections are pinned to their information `Ei`: an erased
projection of the reset object `p` that holds references holds one less and is kept alive by `p`;
one of a non-pointer type stays `nonref`, even where the input drops it.
-/
def pin (Ei : FVarId → Option VarInfo) (Γ : RcCtx) : RcCtx := fun y =>
  match Ei y with
  | some i => some i
  | none => Γ y

theorem pin_of_some (h : Ei y = some i) : pin Ei Γ y = some i := by simp [pin, h]

theorem pin_of_none (h : Ei y = none) : pin Ei Γ y = Γ y := by simp [pin, h]

theorem pin_dropsTo {Γ' : RcCtx} (hd : Γ.DropsTo Γ') : (pin Ei Γ).DropsTo (pin Ei Γ') := by
  intro y
  cases e : Ei y with
  | some i => rw [pin_of_some e, pin_of_some e]; exact dropPt_refl (some i)
  | none => rw [pin_of_none e, pin_of_none e]; exact hd y

/-- The pinned information of an erased projection of `p`. -/
def PinOk (p : FVarId) (i : VarInfo) : Prop :=
  (∃ n, i.mode = .obj n false (some [p]) ∧ i.ty.isPossibleRef = true)
    ∨ (i.mode = .nonref ∧ i.ty.isPossibleRef = false ∧ i.IsObj)

theorem PinOk.live (h : PinOk p i) : i.IsLive := by
  rcases h with ⟨n, hm, -⟩ | ⟨hm, -⟩ <;> simp [VarInfo.IsLive, hm]

theorem pin_set {x : FVarId} {o : Option VarInfo} (hx : Ei x = none)
    : pin Ei (Γ.set x o) = (pin Ei Γ).set x o := by
  grind [pin, RcCtx.set]

theorem pin_bind {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo} (hx : Ei x = none)
    : pin Ei (Γ.bind x ty m c) = (pin Ei Γ).bind x ty m c :=
  pin_set hx

theorem pin_notTok
    (hok : ∀ z i, Ei z = some i → PinOk p i)
    {F : FVarId → Prop} {rs : List FVarId} (h : pin Ei (cΓ F rs Γ) y = some i)
    : i.mode ≠ .token := by
  cases ey : Ei y with
  | some i' =>
    rw [pin_of_some ey] at h
    cases h
    rcases hok y i ey with ⟨n, hm, -⟩ | ⟨hm, -⟩ <;> rw [hm] <;> simp
  | none => rw [pin_of_none ey] at h; exact cΓ_notTok h

/-! ## The reset object stays in scope in front of the `reset` -/

section
variable {L : LetVals} {rs ns : List FVarId}

variable {Γ : RcCtx} {x : FVarId} {S : Sigs}

/-- A variable that holds no pointer after a weakening is in scope with its type before it. -/
theorem nonPtr_back {Γ Γ₀ : RcCtx} {y : FVarId} (hd : Γ.DropsTo Γ₀) (h : Γ₀.NonPtr y)
    : ∃ i, Γ y = some i ∧ i.IsLive ∧ IsObjTy i.ty ∧ ¬ IsIgnoredTy i.ty := by
  obtain ⟨j, hj, hjm, hjo, hji⟩ := h
  obtain ⟨i, hi, hty, hl, -, -⟩ := dt_back hd hj
  exact ⟨i, hi, hl (by simp [VarInfo.IsLive, hjm]), hty ▸ hjo, hty ▸ hji⟩

theorem letTyped_ty {Γ' : RcCtx} {ty : Expr} {v : LetValue .impure} (h : LetTyped S Γ x ty v Γ')
    : ∃ i, Γ' x = some i ∧ i.ty = ty := by
  cases h <;> simp [RcCtx.bind, RcCtx.set]

/-- A projection binds a variable and changes nothing else. -/
theorem letTyped_proj
    {Γ' : RcCtx} {ty : Expr} {v : LetValue .impure} (h : LetTyped S Γ x ty v Γ')
    (hv : (∃ i y h, v = .oproj i y h) ∨ (∃ i y h, v = .uproj i y h)
      ∨ ∃ n off y h, v = .sproj n off y h)
    : ∀ y, y ≠ x → Γ' y = Γ y := by
  intro y hy
  rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h
    <;> simp [RcCtx.bind, RcCtx.set, hy]

/-- The reset object is in scope with an object type in front of the suffix. -/
theorem esuf_p
    {rt : Expr} {J : RcJCtx} {p : FVarId} {decl : LetDecl .impure} {n : Nat}
    {h : Purity.impure = Purity.impure} {k : Code .impure} (hv : decl.value = .reset n p h)
    : ∀ {suf suf' : List (CodeDecl .impure)} {zs : List (Nat × FVarId)},
      ESuf p suf suf' zs
        → ∀ Γ,
          Cons L rs ns Γ → Code.LetsIn L (suf.foldr attachCodeDecl (.let decl k))
            → Code.RsOk rs ns (suf.foldr attachCodeDecl (.let decl k))
            → RcTyped S rt J Γ (suf.foldr attachCodeDecl (.let decl k))
            → ∃ ip, Γ p = some ip ∧ ip.IsLive ∧ IsObjTy ip.ty ∧ ¬ IsIgnoredTy ip.ty
  | _, _, _, .nil, Γ, hc, _, _, ht => by
    obtain ⟨Γ₀, hd, -, hh⟩ := rcTyped_inv ht
    cases hh with
    | deadEnd hde =>
      rw [hv] at hde
      exact nonPtr_back hd hde
    | let_ hx hlet hd' hwf hk =>
      rw [hv] at hlet
      cases hlet with
      | @reset _ _ _ ip _ _ _ _ hty hy hm =>
        obtain ⟨i, hi, hty', hl, -, -⟩ := dt_back hd hy
        have hpr := (hc.weak hd.weak).ref p ip hy (by simp [VarInfo.IsRef, hm])
        refine ⟨i, hi, hl (by simp [VarInfo.IsLive, hm]), ?_⟩
        rw [← hty']
        exact ⟨isObjTy_of_possibleRef hpr, not_ignored_of_possibleRef hpr⟩
  | _, _, _, @ESuf.proj _ d ds ds' zs hd hs, Γ, hc, hl, hr, ht => by
    cases d with
    | «let» decl' =>
      have hpv
          : (∃ i y h, decl'.value = .uproj i y h)
            ∨ ∃ n off y h, decl'.value = .sproj n off y h := by
        rcases decl' with ⟨x', bn', ty', v'⟩
        cases v' <;> simp_all [IsSUProj]
      obtain ⟨Γ₀, hdd, -, hh⟩ := rcTyped_inv ht
      cases hh with
      | deadEnd hde =>
        rcases hpv with ⟨_, _, _, hdv⟩ | ⟨_, _, _, _, hdv⟩ <;> rw [hdv] at hde <;> exact hde.elim
      | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
        have hc₀ := hc.weak hdd.weak
        have hxr : decl'.fvarId ∉ rs := by
          have := hr.1
          rcases hpv with ⟨_, _, _, hdv⟩ | ⟨_, _, _, _, hdv⟩ <;> rw [hdv] at this <;> exact this
        have hc'' := (cons_letTyped hc₀ hlet hl.1 fun h => absurd h hxr).weak hd'.weak
        obtain ⟨ip, hip, hlp, hpr⟩ := esuf_p hv hs Γ'' hc'' hl.2 hr.2 hk
        obtain ⟨ip', hip', hty', hl', -, -⟩ := dt_back hd' hip
        have hxp : decl'.fvarId ≠ p := by
          intro e
          obtain ⟨i₁, hi₁, hty₁⟩ := letTyped_ty hlet
          rw [e, hip'] at hi₁
          cases hi₁
          rw [hty', hty₁] at hpr
          rcases hpv with ⟨_, _, _, hdv⟩ | ⟨_, _, _, _, hdv⟩ <;> rw [hdv] at hlet
          · cases hlet with
            | uproj hty _ _ => exact not_isObjTy_of_scalar hty hpr.1
          · cases hlet with
            | sproj hty _ _ => exact hty hpr.1
        rw [letTyped_proj hlet (.inr hpv) p (Ne.symm hxp)] at hip'
        obtain ⟨i, hi, hty'', hl'', -, -⟩ := dt_back hdd hip'
        exact ⟨i, hi, hl'' (hl' hlp), by rw [← hty'', ← hty']; exact hpr⟩
    | _ => exact hd.elim
  | _, _, _, @ESuf.keep _ decl' i h' n' c pe ds ds' zs hdv hs, Γ, hc, hl, hr, ht
  | _, _, _, @ESuf.erase _ decl' i h' n' c pe ds ds' zs hdv hs, Γ, hc, hl, hr, ht => by
    obtain ⟨Γ₀, hdd, -, hh⟩ := rcTyped_inv ht
    cases hh with
    | deadEnd hde =>
      rw [hdv] at hde
      exact nonPtr_back hdd hde
    | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
      have hc₀ := hc.weak hdd.weak
      have hxr : decl'.fvarId ∉ rs := by have := hr.1; rw [hdv] at this; exact this
      have hc'' := (cons_letTyped hc₀ hlet hl.1 fun h => absurd h hxr).weak hd'.weak
      have hxp : decl'.fvarId ≠ p := by
        intro e
        have hlet' := hlet
        rw [hdv] at hlet'
        cases hlet' with
        | oproj _ hy _ => rw [e] at hx; rw [hx] at hy; cases hy
      obtain ⟨Γ₃, hd₃, -, hh₃⟩ := rcTyped_inv hk
      cases hh₃ with
      | @inc _ _ _ _ _ _ iz m hz hm hpers hchk hobj hn hk' =>
        have hc₃ := cons_inc (hc''.weak hd₃.weak) hz hm
        obtain ⟨ip, hip, hlp, hpr⟩ := esuf_p hv hs _ hc₃ hl.2.2 hr.2 hk'
        simp only [RcCtx.set, Ne.symm hxp, ↓ reduceIte] at hip
        obtain ⟨i₃, hi₃, ht₃, hl₃, -, -⟩ := dt_back hd₃ hip
        obtain ⟨i₂, hi₂, ht₂, hl₂, -, -⟩ := dt_back hd' hi₃
        rw [letTyped_proj hlet (.inl ⟨_, _, _, hdv⟩) p (Ne.symm hxp)] at hi₂
        obtain ⟨i₁, hi₁, ht₁, hl₁, -, -⟩ := dt_back hdd hi₂
        refine ⟨i₁, hi₁, hl₁ (hl₂ (hl₃ hlp)), ?_⟩
        rw [← ht₁, ← ht₂, ← ht₃]
        exact hpr

end

/-! ## Pinned contexts along the suffix -/

section
variable
  {L : LetVals} {rs ns fs : List FVarId} {TT : TTMap} {ρ : FVarId → Option FVarId} {J : RcJCtx}
  {J' : RcJCtxTok}

variable
  {S : Sigs} {rt : Expr} {Γ Γ₀ : RcCtx} {x p : FVarId} {n : Nat} {h : Purity.impure = Purity.impure}
  {k k' c' c₀ : Code .impure} {E : FVarId → Option VarInfo} {decl : LetDecl .impure}

theorem RcTypedH.typed {c : Code .impure} (h : RcTypedH S rt J Γ c) : RcTyped S rt J Γ c := by
  cases h <;>
    (first | exact .unreach | exact .deadEnd ‹_› | apply RcTyped.let_ | apply RcTyped.jp ‹_›
           | apply RcTyped.jmp | apply RcTyped.cases | apply RcTyped.ret | apply RcTyped.inc
           | apply RcTyped.dec | apply RcTyped.uset | apply RcTyped.sset) <;> assumption

theorem xdt_trans {X₁ X₂ X₃ : TokCtx} (h₁ : X₁.DropsTo X₂) (h₂ : X₂.DropsTo X₃)
    : X₁.DropsTo X₃ := by
  refine ⟨
    fun t ti h => ?_,
    fun y f h => h₁.2.1 y f (h₂.2.1 y f h),
    fun y b h => h₁.2.2 y b (h₂.2.2 y b h)
  ⟩
  obtain ⟨ti₂, h2, l2⟩ := h₂.1 t ti h
  obtain ⟨ti₁, h1, l1⟩ := h₁.1 t ti₂ h2
  exact ⟨ti₁, h1, l2.1.trans l1.1, l2.2.1.trans l1.2.1, fun j hj => l2.2.2 j (l1.2.2 j hj)⟩

theorem set_set_ctx (Γ : RcCtx) (x : FVarId) (o o' : Option VarInfo)
    : (Γ.set x o).set x o' = Γ.set x o' := by
  funext y; by_cases e : y = x <;> simp [RcCtx.set, e]

/-- The input entry of an erased projection with pinned information `i`. -/
def PinSt (p : FVarId) (i : VarInfo) (o : Option VarInfo) : Prop :=
  (∃ k b,
      1 ≤ k ∧ i.mode = .obj (k - 1) false (some [p]) ∧ i.ctor? = none ∧ (b = some [p] ∨ b = none)
        ∧ o = some ⟨.obj k false b, i.ty, none⟩)
    ∨ (i.mode = .nonref ∧ i.ctor? = none ∧ (o = none ∨ o = some i))

theorem PinSt.drop
    {i : VarInfo} {o o' : Option VarInfo} (hok : PinOk p i) (hs : PinSt p i o) (hd : DropPt o o')
    : PinSt p i o' := by
  rcases hs with ⟨k, b, hk, hm, hc, hb, rfl⟩ | ⟨hm, hc, rfl | rfl⟩
  · cases o' with
    | none => simp only [DropPt] at hd; omega
    | some i' =>
      simp only [DropPt] at hd
      obtain ⟨hty, hc', hm'⟩ := hd
      rcases i' with ⟨m', ty', c'⟩
      simp only at hty hc' hm'
      subst hty
      cases m' <;> simp only at hm'
      rename_i n' e' b'
      obtain ⟨rfl, he, hb'⟩ := hm'
      refine .inl ⟨n', b', hk, hm, hc, ?_, ?_⟩
      · grind
      · cases e' <;> simp_all
  · cases o' with
    | none => exact .inr ⟨hm, hc, .inl rfl⟩
    | some _ => simp [DropPt] at hd
  · cases o' with
    | none => exact .inr ⟨hm, hc, .inl rfl⟩
    | some i' =>
      refine .inr ⟨hm, hc, .inr ?_⟩
      have hnp : i.ty.isPossibleRef = false := by grind [PinOk, PinSt, DropPt]
      simp only [DropPt] at hd
      obtain ⟨hty, hc', hm'⟩ := hd
      rcases i' with ⟨m', ty', c'⟩
      rcases i with ⟨mi, tyi, ci⟩
      simp only at hty hc' hm' hm hc hnp ⊢
      subst hm hc hty
      cases m' <;> simp_all

/-- `E` with the pinned information `i` of `z`. -/
def pset (E : FVarId → Option VarInfo) (z : FVarId) (i : VarInfo) : FVarId → Option VarInfo :=
  fun y => if y = z then some i else E y

theorem pin_pset {z : FVarId} {i : VarInfo} : pin (pset E z i) Γ = (pin E Γ).set z (some i) := by
  funext y; by_cases e : y = z <;> simp [pin, pset, RcCtx.set, e]

/-- The pinned information of an erased projection of `p` of type `ty` with `inc` count `n`. -/
def pinInfo (p : FVarId) (ty : Expr) (n : Nat) : VarInfo :=
  if ty.isPossibleRef then ⟨.obj (n - 1) false (some [p]), ty, none⟩ else ⟨.nonref, ty, none⟩

/-- The pinned projections `E` at input context `Γ`, input code `c₀` and output code `c'`. -/
structure EOk
    (TT : TTMap) (p : FVarId) (E : FVarId → Option VarInfo) (Γ : RcCtx) (c₀ c' : Code .impure)
    : Prop where
  hp : E p = none
  ok : ∀ z i, E z = some i → PinOk p i
  st : ∀ z i, E z = some i → PinSt p i (Γ z)
  b0 : ∀ z i, E z = some i → z ∉ Code.binders c₀
  b1 : ∀ z i, E z = some i → z ∉ Code.binders c'
  nf : ∀ z i, E z = some i → ∀ t r, TT t = some r → r.f ≠ z

theorem EOk.drop (h : EOk TT p E Γ c₀ c') (hd : Γ.DropsTo Γ₀) : EOk TT p E Γ₀ c₀ c' := {
  h with
  st := fun z i hz => (h.st z i hz).drop (h.ok z i hz) (hd z)
}

theorem EOk.none0 (h : EOk TT p E Γ c₀ c') (hx : x ∈ Code.binders c₀) : E x = none := by
  cases e : E x with
  | none => rfl
  | some i => exact absurd hx (h.b0 x i e)

theorem EOk.none1 (h : EOk TT p E Γ c₀ c') (hx : x ∈ Code.binders c') : E x = none := by
  cases e : E x with
  | none => rfl
  | some i => exact absurd hx (h.b1 x i e)

/-- The reset object is live in every context the code is typed in. -/
def PLive
    (S : Sigs) (rt : Expr) (L : LetVals) (rs ns : List FVarId) (J : RcJCtx) (p : FVarId)
    (c₀ : Code .impure)
    : Prop :=
  ∀ Γ,
    Cons L rs ns Γ → Code.LetsIn L c₀ → Code.RsOk rs ns c₀ → RcTyped S rt J Γ c₀
      → ∃ ip, Γ p = some ip ∧ ip.IsLive ∧ IsObjTy ip.ty ∧ ¬ IsIgnoredTy ip.ty

/--
The goal of the typing proof in front of a `reset`, with the erased projections pinned by `E`.
-/
def GoalP
    (S : Sigs) (rt : Expr) (L : LetVals) (rs ns fs : List FVarId) (TT : TTMap)
    (ρ : FVarId → Option FVarId) (J : RcJCtx) (J' : RcJCtxTok) (p : FVarId)
    (E : FVarId → Option VarInfo) (c₀ c' : Code .impure)
    : Prop :=
  ∀ Γ,
    Inv L rs ns fs TT ρ J J' Γ c₀ c' → RcTyped S rt J Γ c₀ → EOk TT p E Γ c₀ c'
      → RcTypedTok S rt J' (pin E (oΓ TT fs Γ)) (cX L ρ TT Γ) c'

theorem PinSt.ty {i j : VarInfo} (h : PinSt p i (some j)) : j.ty = i.ty := by
  rcases h with ⟨_, _, -, -, -, -, h⟩ | ⟨-, -, h | h⟩ <;> cases h <;> rfl

theorem EOk.ty (h : EOk TT p E Γ c₀ c') : ∀ z i j, E z = some i → Γ z = some j → j.ty = i.ty :=
  fun z i j hz hj => (hj ▸ h.st z i hz : PinSt p i (some j)).ty

theorem pin_cΓ_wf
    {F : FVarId → Prop}
    (hwf : Γ.WF) (hpE : E p = none) (hok : ∀ z i, E z = some i → PinOk p i)
    (hty : ∀ z i j, E z = some i → Γ z = some j → j.ty = i.ty)
    (hp : ∃ ip, Γ p = some ip ∧ ip.IsLive ∧ IsObjTy ip.ty ∧ ¬ IsIgnoredTy ip.ty)
    : (pin E (cΓ F rs Γ)).WF := by
  obtain ⟨ip, h1, h2, -, h3⟩ := hp
  intro y i n e ps hy hm q hq
  cases ey : E y with
  | some i' =>
    rw [pin_of_some ey] at hy
    cases hy
    rcases hok y i ey with ⟨n', hm', -⟩ | ⟨hm', -⟩ <;> rw [hm'] at hm <;> cases hm
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨_, by rw [pin_of_none hpE, cΓ_some h1 (isTok_of_live h2)], by simpa using h2, by simpa using h3⟩
  | none =>
    rw [pin_of_none ey] at hy
    cases hyΓ : Γ y with
    | none =>
      simp only [cΓ, hyΓ] at hy
      split at hy <;> cases hy
      simp [flagInfo] at hm
    | some j =>
      simp only [cΓ, hyΓ] at hy
      split at hy <;> cases hy
      simp only [fgt_mode] at hm
      obtain ⟨jq, hq', hql, hqi⟩ := hwf y j n e ps hyΓ hm q hq
      cases eq : E q with
      | some iq => exact ⟨iq, pin_of_some eq, (hok q iq eq).live, hty q iq jq eq hq' ▸ hqi⟩
      | none =>
        exact ⟨_, by rw [pin_of_none eq, cΓ_some hq' (isTok_of_live hql)], by simpa using hql, by simpa using hqi⟩

/-- A weakening of the input context is a weakening of the pinned output contexts. -/
theorem Inv.pout_weaken
    (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c') (hE : EOk TT p E Γ c₀ c') (hd : Γ.DropsTo Γ₀)
    (hw : Γ₀ = Γ ∨ Γ₀.WF)
    (hp : ∃ ip, Γ₀ p = some ip ∧ ip.IsLive ∧ IsObjTy ip.ty ∧ ¬ IsIgnoredTy ip.ty)
    (h : RcTypedTok S rt J' (pin E (oΓ TT fs Γ₀)) (cX L ρ TT Γ₀) c')
    : RcTypedTok S rt J' (pin E (oΓ TT fs Γ)) (cX L ρ TT Γ) c' := by
  rcases hw with rfl | hw
  · exact h
  · have hf : FlagOf TT Γ₀ = FlagOf TT Γ := flagOf_congr fun t => (dt_tok hd t).symm
    simp only [oΓ, hf] at h ⊢
    exact .weaken (pin_dropsTo (cΓ_dropsTo hd hi.hF)) (pin_cΓ_wf hw hE.hp hE.ok (hE.drop hd).ty hp)
      (cX_dropsTo hd fun q t h => (hi.ri q t h).1) h

/-- A projection whose parent is in a context is one in the pinned context. -/
theorem pin_letTyped_proj
    {Γ' : RcCtx} {ty : Expr} {v : LetValue .impure} (h : LetTyped S Γ x ty v Γ')
    (hv : (∃ i y h, v = .oproj i y h) ∨ (∃ i y h, v = .uproj i y h)
      ∨ ∃ n off y h, v = .sproj n off y h)
    (hx : E x = none) (hy : ∀ y iy j, E y = some iy → Γ y = some j → j.IsRef → iy.IsRef)
    (hn : ∀ y iy j, E y = some iy → Γ y = some j → j.NonPtr → iy.NonPtr)
    : LetTyped S (pin E Γ) x ty v (pin E Γ') := by
  have hr : ∀ {y j}, Γ y = some j → j.IsRef → ∃ j', pin E Γ y = some j' ∧ j'.IsRef := by
    intro y j h1 h2
    cases e : E y with
    | some iy => exact ⟨iy, pin_of_some e, hy y iy j e h1 h2⟩
    | none => exact ⟨j, by rw [pin_of_none e]; exact h1, h2⟩
  have hrn
      : ∀ {y j},
        Γ y = some j → j.IsRef ∨ j.NonPtr → ∃ j', pin E Γ y = some j' ∧ (j'.IsRef ∨ j'.NonPtr) := by
    intro y j h1 h2
    cases e : E y with
    | some iy => exact ⟨iy, pin_of_some e, h2.imp (hy y iy j e h1) (hn y iy j e h1)⟩
    | none => exact ⟨j, by rw [pin_of_none e]; exact h1, h2⟩
  rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · cases h with
    | oproj hty hy' hr' =>
      obtain ⟨j', h1, h2⟩ := hr hy' hr'; rw [pin_bind hx]; exact .oproj hty h1 h2
  · cases h with
    | uproj hty hy' hr' =>
      obtain ⟨j', h1, h2⟩ := hrn hy' hr'; rw [pin_bind hx]; exact .uproj hty h1 h2
  · cases h with
    | sproj hty hy' hr' =>
      obtain ⟨j', h1, h2⟩ := hrn hy' hr'; rw [pin_bind hx]; exact .sproj hty h1 h2

/-- A pinned projection that holds no pointer keeps its information. -/
theorem EOk.nonPtr {F : FVarId → Prop} (hE : EOk TT p E Γ c₀ c')
    : ∀ y iy j, E y = some iy → cΓ F rs Γ y = some j → j.NonPtr → iy.NonPtr := by
  intro y iy j hy hj hn
  rcases hE.st y iy hy with ⟨k, b, -, -, -, -, he⟩ | ⟨hm, -, he | he⟩
  · rw [cΓ_some he rfl] at hj; cases hj; simp [VarInfo.NonPtr] at hn
  · simp only [cΓ, he] at hj
    split at hj
    · cases hj
      exact absurd hn.2.1 (not_isObjTy_of_scalar (t := .uint8) rfl)
    · cases hj
  · rw [cΓ_some he (by simp [hm, Mode.isTok])] at hj; cases hj; exact fgt_nonPtr.1 hn

/-- The pinned output context keeps the variables that hold no pointer. -/
theorem EOk.pin_nonPtr {F : FVarId → Prop} (hE : EOk TT p E Γ c₀ c') {y : FVarId} (h : Γ.NonPtr y)
    : (pin E (cΓ F rs Γ)).NonPtr y := by
  have h' := cΓ_nonPtr (F := F) (rs := rs) h
  obtain ⟨j, hj, hn⟩ := h'
  cases e : E y with
  | some iy => exact ⟨iy, pin_of_some e, hE.nonPtr y iy j e hj hn⟩
  | none => exact ⟨j, by rw [pin_of_none e]; exact hj, hn⟩

/-- A pinned projection that is a parent in the output context has pinned references. -/
theorem EOk.parent {F : FVarId → Prop} (hE : EOk TT p E Γ c₀ c')
    : ∀ y iy j, E y = some iy → cΓ F rs Γ y = some j → j.IsRef → iy.IsRef := by
  intro y iy j hy hj hr
  rcases hE.st y iy hy with ⟨k, b, -, hm, -, -, -⟩ | ⟨hm, -, ho⟩
  · simp [VarInfo.IsRef, hm]
  · exfalso
    rcases ho with ho | ho
    · simp only [cΓ, ho] at hj
      split at hj
      · cases hj; simp [VarInfo.IsRef, flagInfo] at hr
      · cases hj
    · rw [cΓ_some ho (by simp [hm, Mode.isTok])] at hj
      cases hj
      simp [VarInfo.IsRef, hm] at hr

theorem EOk.letStep
    {Γ' Γ'' : RcCtx}
    (hE : EOk TT p E Γ₀ (.let decl k) (.let decl k')) (hsame : ∀ y, y ≠ decl.fvarId → Γ' y = Γ₀ y)
    (hd : Γ'.DropsTo Γ'')
    : EOk TT p E Γ'' k k' where
  hp := hE.hp
  ok := hE.ok
  st z i hz := by
    have hzx : z ≠ decl.fvarId := fun e => hE.b0 z i hz (by simp [Code.binders, e])
    have := hE.st z i hz
    rw [← hsame z hzx] at this
    exact this.drop (hE.ok z i hz) (hd z)
  b0 z i hz hm := hE.b0 z i hz (by simp [Code.binders, hm])
  b1 z i hz hm := hE.b1 z i hz (by simp [Code.binders, hm])
  nf := hE.nf

theorem PLive.inc
    {S : Sigs} {rt : Expr} {p x : FVarId} {n : Nat} {chk pe : Bool}
    {hh : Purity.impure = Purity.impure} {k : Code .impure} (h : PLive S rt L rs ns J p k)
    : PLive S rt L rs ns J p (.inc x n chk pe k hh) := by
  intro Γ hc hl hr ht
  obtain ⟨Γ₃, hd, -, hh'⟩ := rcTyped_inv ht
  cases hh' with
  | @inc _ _ _ _ _ _ i m hx hm hpers hchk hobj hn hk =>
    obtain ⟨ip, hip, hlp, hpr⟩ := h _ (cons_inc (hc.weak hd.weak) hx hm) hl.2 hr hk
    have : ∃ i₃, Γ₃ p = some i₃ ∧ i₃.IsLive ∧ i₃.ty = ip.ty := by
      by_cases e : p = x
      · subst e
        simp only [RcCtx.set, ↓ reduceIte, Option.some.injEq] at hip
        subst hip
        refine ⟨i, hx, ?_, rfl⟩
        rcases i with ⟨im, _, _⟩
        cases im <;> simp_all [VarInfo.IsLive]
      · simp only [RcCtx.set, e, ↓ reduceIte] at hip; exact ⟨ip, hip, hlp, rfl⟩
    obtain ⟨i₃, h3, hl3, ht3⟩ := this
    obtain ⟨i₀, hi₀, hty, hl, -, -⟩ := dt_back hd h3
    exact ⟨i₀, hi₀, hl hl3, by rw [← hty, ht3]; exact hpr⟩

/-- A weakening keeps a variable that holds no references and has no shape. -/
theorem dropPt_fix
    {i i' : VarInfo} (h : DropPt (some i) (some i')) (hc : i.ctor? = none)
    (hm : (∃ b, i.mode = .obj 0 false b) ∨ (i.mode = .nonref ∧ i.ty.isPossibleRef = false))
    : i' = i := by
  simp only [DropPt] at h
  obtain ⟨hty, hc', hm'⟩ := h
  rcases i with ⟨mi, ty, ci⟩
  rcases i' with ⟨mi', ty', ci'⟩
  simp only at hty hc' hm' hc hm ⊢
  subst hty hc
  have : ci' = none := by rcases hc' with h | h <;> exact h
  subst this
  rcases hm with ⟨b, rfl⟩ | ⟨rfl, hp⟩
  · cases mi' <;> simp_all
  · cases mi' <;> simp_all

theorem proj_nr
    {v : LetValue .impure}
    (hv : (∃ i y h, v = .oproj i y h) ∨ (∃ i y h, v = .uproj i y h)
      ∨ ∃ n off y h, v = .sproj n off y h)
    : (∀ n p h, v ≠ .reset n p h) ∧ ∀ y info u xs h, v ≠ .reuse y info u xs h := by
  grind

/-- A projection in front of a `reset`. -/
theorem pin_let
    {Γ' Γ'' : RcCtx}
    (hi₀ : Inv L rs ns fs TT ρ J J' Γ₀ (.let decl k) (.let decl k'))
    (hE : EOk TT p E Γ₀ (.let decl k) (.let decl k')) (hx : Γ₀ decl.fvarId = none)
    (hlet : LetTyped S Γ₀ decl.fvarId decl.type decl.value Γ')
    (hv : (∃ i y h, decl.value = .oproj i y h) ∨ (∃ i y h, decl.value = .uproj i y h)
      ∨ ∃ n off y h, decl.value = .sproj n off y h)
    (hd' : Γ'.DropsTo Γ'') (hwf : Γ''.WF) (hE'' : EOk TT p E Γ'' k k')
    (hp'' : ∃ ip, Γ'' p = some ip ∧ ip.IsLive ∧ IsObjTy ip.ty ∧ ¬ IsIgnoredTy ip.ty)
    (h : RcTypedTok S rt J' (pin E (oΓ TT fs Γ'')) (cX L ρ TT Γ'') k')
    : RcTypedTok S rt J' (pin E (oΓ TT fs Γ₀)) (cX L ρ TT Γ₀) (.let decl k') := by
  obtain ⟨hnr, hnu'⟩ := proj_nr hv
  have htok : ∀ t, IsTok Γ'' t ↔ IsTok Γ₀ t := fun t =>
    ((dt_tok hd' t).symm).trans (letTyped_tok hlet hx hnr hnu' t)
  have hxb' : decl.fvarId ∈ Code.binders (.let decl k') := by simp [Code.binders]
  have hxrs : decl.fvarId ∉ rs := by
    have := hi₀.rsok.1
    split at this
    · rename_i hv'; exact absurd hv' (hnu' _ _ _ _ _)
    · exact this
  have hF : FlagOf TT Γ'' = FlagOf TT Γ₀ := flagOf_congr htok
  have hxF : ¬ FlagOf TT Γ₀ decl.fvarId := hi₀.notFlag hxb'
  have hxE : E decl.fvarId = none := hE.none1 hxb'
  have hwf' : (pin E (cΓ (FlagOf TT Γ₀) fs Γ'')).WF := pin_cΓ_wf hwf hE''.hp hE''.ok hE''.ty hp''
  simp only [oΓ, hF] at h ⊢
  refine .let_ (by rw [pin_of_none hxE]; exact cΓ_none hx hxF)
    (cX_toks_none fun ⟨i, h, _⟩ => by rw [hx] at h; cases h)
    (pin_letTyped_proj (cΓ_letTyped hlet hi₀.hF hxF (fun h => hxrs (hi₀.fsub _ h)) hnr hnu') hv hxE
      hE.parent hE.nonPtr)
    (pin_dropsTo (cΓ_dropsTo hd' fun y hy => ?_)) hwf'
    (.weaken (RcCtx.DropsTo.refl _) hwf' (letX_dropsTo hi₀ hx hlet hd' hnr hnu') h)
  by_cases e : y = decl.fvarId
  · subst e; exact absurd hy hxF
  · exact hlet.none_of_none (hi₀.hF y hy) e

/-- An `inc` of a variable that is not pinned. -/
theorem pin_inc
    {chk pe : Bool} {hh : Purity.impure = Purity.impure}
    (hxE : E x = none) (hpl : PLive S rt L rs ns J p k)
    (ih : GoalP S rt L rs ns fs TT ρ J J' p E k k')
    : GoalP S rt L rs ns fs TT ρ J J' p E (.inc x n chk pe k hh) (.inc x n chk pe k' hh) := by
  intro Γ hi ht hE
  obtain ⟨Γ₀, hd, hw, hh₀⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  have hE₀ := hE.drop hd
  refine hi.pout_weaken hE hd hw (hpl.inc Γ₀ hi₀.cons hi₀.lets hi₀.rsok hh₀.typed) ?_
  cases hh₀ with
  | @inc _ _ _ _ _ _ i m hx hm hpers hchk hobj hn hk =>
    obtain ⟨hnt, hmt, hmn⟩ := incMode_props hm
    have htok := setMode_tok hx (hmt.trans hnt.symm)
    have hinv := hi₀.incStep (k' := k') rfl hx hm
    have hE₄ : EOk TT p E (Γ₀.set x (some { i with mode := m })) k k' := {
      hE₀ with
      st := fun z iz hz => by
        have hzx : z ≠ x := fun e => by rw [e, hxE] at hz; cases hz
        simpa [hzx] using hE₀.st z iz hz
    }
    have hres := ih _ hinv hk hE₄
    have hF : FlagOf TT (Γ₀.set x (some { i with mode := m })) = FlagOf TT Γ₀ := flagOf_congr htok
    have hX : cX L ρ TT (Γ₀.set x (some { i with mode := m })) = cX L ρ TT Γ₀ :=
      cX_congr (setMode_dom hx) htok (fun _ _ => rfl)
    have hxF : ¬ FlagOf TT Γ₀ x := fun e => by rw [hi₀.hF x e] at hx; cases hx
    simp only [oΓ, hF, hX] at hres
    rw [cΓ_set hxF, pin_set hxE] at hres
    simp only [Option.bind_some, hmt, Bool.false_eq_true, ↓ reduceIte, fgt_setMode _ _ _ hmn]
      at hres
    refine .inc ((pin_of_none hxE).trans (cΓ_some hx hnt))
      (by simp only [fgt_mode, fgt_isObj]; revert hm; cases i.mode <;> exact id) (by simpa using hpers)
      (fun hc => isPtr_fgt hi₀.cons hi₀.fsub hx (hi₀.annot.1 hc) (hchk hc))
      (by simpa using hobj) hn hres

theorem walk_proj
    (hv : (∃ i y h, decl.value = .uproj i y h) ∨ ∃ n off y h, decl.value = .sproj n off y h)
    (hpl : PLive S rt L rs ns J p (.let decl k)) (hplk : PLive S rt L rs ns J p k)
    (ih : GoalP S rt L rs ns fs TT ρ J J' p E k k')
    : GoalP S rt L rs ns fs TT ρ J J' p E (.let decl k) (.let decl k') := by
  intro Γ hi ht hE
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  have hE₀ := hE.drop hd
  refine hi.pout_weaken hE hd hw (hpl Γ₀ hi₀.cons hi₀.lets hi₀.rsok hh.typed) ?_
  cases hh with
  | deadEnd hde =>
    rcases hv with ⟨_, _, _, hdv⟩ | ⟨_, _, _, _, hdv⟩ <;> rw [hdv] at hde <;> exact hde.elim
  | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
    have hv'
        : (∃ i y h, decl.value = .oproj i y h) ∨ (∃ i y h, decl.value = .uproj i y h)
          ∨ ∃ n off y h, decl.value = .sproj n off y h :=
      .inr hv
    obtain ⟨hnr, hnu'⟩ := proj_nr hv'
    have hinv := hi₀.letStep hx hlet hd' hwf hnr hnu'
    have hE'' := hE₀.letStep (letTyped_proj hlet hv') hd'
    exact pin_let hi₀ hE₀ hx hlet hv' hd' hwf hE'' (hplk Γ'' hinv.cons hinv.lets hinv.rsok hk)
      (ih Γ'' hinv hk hE'')

theorem walk_keep
    {i : Nat} {chk pe : Bool} {hh : Purity.impure = Purity.impure} (hv : decl.value = .oproj i p h)
    (hpl : PLive S rt L rs ns J p (.let decl (.inc decl.fvarId n chk pe k hh)))
    (hplk : PLive S rt L rs ns J p k) (ih : GoalP S rt L rs ns fs TT ρ J J' p E k k')
    : GoalP S rt L rs ns fs TT ρ J J' p E (.let decl (.inc decl.fvarId n chk pe k hh))
      (.let decl (.inc decl.fvarId n chk pe k' hh)) := by
  intro Γ hi ht hE
  obtain ⟨Γ₀, hd, hw, hh₀⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  have hE₀ := hE.drop hd
  refine hi.pout_weaken hE hd hw (hpl Γ₀ hi₀.cons hi₀.lets hi₀.rsok hh₀.typed) ?_
  cases hh₀ with
  | deadEnd hde => exact .deadEnd (by rw [hv] at hde ⊢; exact hE₀.pin_nonPtr hde)
  | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
    have hv'
        : (∃ i y h, decl.value = .oproj i y h) ∨ (∃ i y h, decl.value = .uproj i y h)
          ∨ ∃ n off y h, decl.value = .sproj n off y h :=
      .inl ⟨i, p, h, hv⟩
    obtain ⟨hnr, hnu'⟩ := proj_nr hv'
    have hinv := hi₀.letStep hx hlet hd' hwf hnr hnu'
    have hE'' := hE₀.letStep (letTyped_proj hlet hv') hd'
    have hxE : E decl.fvarId = none := hE₀.none0 (by simp [Code.binders])
    exact pin_let hi₀ hE₀ hx hlet hv' hd' hwf hE'' (hplk.inc Γ'' hinv.cons hinv.lets hinv.rsok hk)
      (pin_inc hxE hplk ih Γ'' hinv hk hE'')

theorem pinInfo_ok {ty : Expr} (ho : VarInfo.IsObj ⟨.nonref, ty, none⟩)
    : PinOk p (pinInfo p ty n) := by
  grind [VarInfo.IsObj, PinOk, pinInfo]

/-- An erased projection: its `inc` loses one count, and it is pinned from then on. -/
theorem walk_erase
    {i : Nat} {chk pe : Bool} {hh : Purity.impure = Purity.impure} (hv : decl.value = .oproj i p h)
    (hpl : PLive S rt L rs ns J p (.let decl (.inc decl.fvarId n chk pe k hh)))
    (hplk : PLive S rt L rs ns J p k)
    (ih : GoalP S rt L rs ns fs TT ρ J J' p (pset E decl.fvarId (pinInfo p decl.type n)) k k')
    : GoalP S rt L rs ns fs TT ρ J J' p E (.let decl (.inc decl.fvarId n chk pe k hh))
      (.let decl (if n = 1 then k' else .inc decl.fvarId (n - 1) chk pe k' hh)) := by
  intro Γ hi ht hE
  obtain ⟨Γ₀, hd, hw, hh₀⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  have hE₀ := hE.drop hd
  refine hi.pout_weaken hE hd hw (hpl Γ₀ hi₀.cons hi₀.lets hi₀.rsok hh₀.typed) ?_
  cases hh₀ with
  | deadEnd hde => exact .deadEnd (by rw [hv] at hde ⊢; exact hE₀.pin_nonPtr hde)
  | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
    have hlet0 := hlet
    rw [hv] at hlet
    cases hlet with
    | @oproj _ _ _ jp hty hpj hpr =>
      obtain ⟨Γ₃, hd₃, hw₃, hh₃⟩ := rcTyped_inv hk
      cases hh₃ with
      | @inc _ _ _ _ _ _ iz m hz hm hpers hchk hobj hn hk' =>
        have hv'
            : (∃ i y h, decl.value = .oproj i y h) ∨ (∃ i y h, decl.value = .uproj i y h)
              ∨ ∃ n off y h, decl.value = .sproj n off y h :=
          .inl ⟨i, p, h, hv⟩
        obtain ⟨hnr, hnu'⟩ := proj_nr hv'
        have hb'
            : Code.binders (if n = 1 then k' else Code.inc decl.fvarId (n - 1) chk pe k' hh)
              = Code.binders k' := by
          split <;> rfl
        have hi₁ := hi₀.letStep hx hlet0 hd' hwf hnr hnu'
        have hi₂ := hi₁.drop hd₃ hw₃
        have hi₄ := hi₂.incStep hb' hz hm
        -- the entry of the projection
        let mode₀ : Mode := if decl.type.isPossibleRef then .obj 0 false (some [p]) else .nonref
        have hz'
            : (Γ₀.bind decl.fvarId decl.type (.obj 0 false (some [p]))) decl.fvarId
              = some ⟨mode₀, decl.type, none⟩ := by
          simp [RcCtx.bind, RcCtx.set, mode₀]
        have hfix
            : ∀ i',
              DropPt (some (⟨mode₀, decl.type, none⟩ : VarInfo)) (some i')
                → i' = ⟨mode₀, decl.type, none⟩ := fun i' hd =>
          dropPt_fix hd rfl (by
            simp only [mode₀]
            split
            · exact .inl ⟨_, rfl⟩
            · exact .inr ⟨rfl, by simpa using (by assumption : ¬ decl.type.isPossibleRef = true)⟩)
        have hiz : iz = ⟨mode₀, decl.type, none⟩ := by
          cases e'' : Γ'' decl.fvarId with
          | none => rw [hd₃.weak.dom e''] at hz; cases hz
          | some i'' =>
            have h1 := hfix i'' (by have := hd' decl.fvarId; rw [hz', e''] at this; exact this)
            subst h1
            exact hfix iz (by have := hd₃ decl.fvarId; rw [e'', hz] at this; exact this)
        subst hiz
        have hnt0 : mode₀.isTok = false := by simp only [mode₀]; split <;> rfl
        have hmt : m.isTok = mode₀.isTok := by
          rw [hnt0]; split at hm <;> simp_all [Mode.isTok]
        have hxb : decl.fvarId ∈ Code.binders (.let decl (.inc decl.fvarId n chk pe k hh)) := by
          simp [Code.binders]
        have hxb'
            : decl.fvarId ∈ Code.binders (.let decl
              (if n = 1 then k' else Code.inc decl.fvarId (n - 1) chk pe k' hh)) := by
          simp [Code.binders]
        have hxE : E decl.fvarId = none := hE₀.none0 hxb
        have hxF : ¬ FlagOf TT Γ₀ decl.fvarId := hi₀.notFlag hxb'
        have hxrs : decl.fvarId ∉ rs := by have := hi₀.rsok.1; rw [hv] at this; exact this
        have hzp : decl.fvarId ≠ p := fun e => by rw [e, hpj] at hx; cases hx
        have hndi := hi₀.ndi
        simp only [Code.binders, List.nodup_cons] at hndi
        have hnd := hi₀.nd
        rw [Code.binders, hb', List.nodup_cons] at hnd
        let Γ₄ := Γ₃.set decl.fvarId (some { (⟨mode₀, decl.type, none⟩ : VarInfo) with mode := m })
        have h4 : ∀ y, y ≠ decl.fvarId → Γ₄ y = Γ₃ y := fun y e => by simp [Γ₄, e]
        have h1
            : ∀ y,
              y ≠ decl.fvarId
                → (Γ₀.bind decl.fvarId decl.type (.obj 0 false (some [p]))) y
                  = Γ₀ y := fun y e => by
          simp [e]
        have hobj' : VarInfo.IsObj ⟨.nonref, decl.type, none⟩ := by
          unfold VarInfo.IsObj at hobj ⊢; exact hobj
        -- the pinned projections after the `inc`
        have hE₄ : EOk TT p (pset E decl.fvarId (pinInfo p decl.type n)) Γ₄ k k' := {
          hp := by simp [pset, Ne.symm hzp, hE₀.hp]
          ok := fun z iz hz => by
            simp only [pset] at hz
            split at hz
            · cases hz; exact pinInfo_ok hobj'
            · exact hE₀.ok z iz hz
          st := fun z iz hz => by
            simp only [pset] at hz
            split at hz
            · rename_i e
              subst e
              cases hz
              simp only [Γ₄, RcCtx.set, ↓ reduceIte]
              unfold pinInfo
              simp only [mode₀] at hm ⊢
              split
              · rename_i hpr'
                simp only [hpr', ↓ reduceIte] at hm
                subst hm
                exact .inl ⟨n, some [p], hn, rfl, rfl, .inl rfl, by simp⟩
              · rename_i hpr'
                simp only [hpr', Bool.false_eq_true, ↓ reduceIte] at hm
                obtain ⟨-, -, rfl⟩ := hm
                exact .inr ⟨rfl, rfl, .inr rfl⟩
            · rename_i e
              have := hE₀.st z iz hz
              rw [← h1 z e] at this
              rw [h4 z e]
              exact (this.drop (hE₀.ok z iz hz) (hd' z)).drop (hE₀.ok z iz hz) (hd₃ z)
          b0 := fun z iz hz hm' => by
            simp only [pset] at hz
            split at hz
            · rename_i e; subst e; exact hndi.1 hm'
            · exact hE₀.b0 z iz hz (by simp [Code.binders, hm'])
          b1 := fun z iz hz hm' => by
            simp only [pset] at hz
            split at hz
            · rename_i e; subst e; exact hnd.1 hm'
            · exact hE₀.b1 z iz hz (by simp [Code.binders, hb', hm'])
          nf := fun z iz hz t' r hr => by
            simp only [pset] at hz
            split at hz
            · rename_i e; subst e; exact fun e' => (hi₀.flag t' r hr).2 (e' ▸ hxb')
            · exact hE₀.nf z iz hz t' r hr
        }
        have hp₄ := hplk Γ₄ hi₄.cons hi₄.lets hi₄.rsok hk'
        have hres := ih Γ₄ hi₄ hk' hE₄
        have htok4 : ∀ t, IsTok Γ₄ t ↔ IsTok Γ₀ t := fun t =>
          (setMode_tok hz hmt t).trans
            (((dt_tok hd₃ t).symm).trans
              (((dt_tok hd' t).symm).trans (letTyped_tok hlet0 hx hnr hnu' t)))
        have hF4 : FlagOf TT Γ₄ = FlagOf TT Γ₀ := flagOf_congr htok4
        simp only [oΓ, hF4] at hres ⊢
        -- the output `let`
        let E₀ := pset E decl.fvarId ⟨mode₀, decl.type, none⟩
        have hok₀ : PinOk p ⟨mode₀, decl.type, none⟩ := by
          simp only [mode₀]
          split
          · exact .inl ⟨0, rfl, by assumption⟩
          · exact .inr
              ⟨rfl, by simpa using (by assumption : ¬ decl.type.isPossibleRef = true), hobj'⟩
        have hwfT : (pin E₀ (cΓ (FlagOf TT Γ₀) fs Γ₄)).WF := by
          refine pin_cΓ_wf hi₄.wf (by simp [E₀, pset, Ne.symm hzp, hE₀.hp])
            (fun z iz hz => ?_)
            (fun z iz j hz hj => ?_)
            hp₄
          · simp only [E₀, pset] at hz
            split at hz
            · cases hz; exact hok₀
            · exact hE₀.ok z iz hz
          · simp only [E₀, pset] at hz
            split at hz
            · subst z; cases hz; simp [Γ₄] at hj; rw [← hj]
            · exact hE₄.ty z iz j (by simp [pset, *]) hj
        have hF'
            : ∀ y,
              FlagOf TT Γ₀ y
                → (Γ₀.bind decl.fvarId decl.type (.obj 0 false (some [p]))) y = none := by
          intro y hy
          have hyz : y ≠ decl.fvarId := fun e => hxF (e ▸ hy)
          rw [h1 y hyz]
          exact hi₀.hF y hy
        have hdrop : (pin E
              (cΓ (FlagOf TT Γ₀) fs
                (Γ₀.bind decl.fvarId decl.type (.obj 0 false (some [p]))))).DropsTo
            (pin E₀ (cΓ (FlagOf TT Γ₀) fs Γ₄)) := by
          intro y
          by_cases e : y = decl.fvarId
          · subst e
            rw [pin_of_none hxE, cΓ_some hz' hnt0,
              pin_of_some (i := ⟨mode₀, decl.type, none⟩) (by simp [E₀, pset])]
            have : fgt fs decl.fvarId ⟨mode₀, decl.type, none⟩ = ⟨mode₀, decl.type, none⟩ := by
              unfold fgt; split <;> rfl
            rw [this]
            exact dropPt_refl (some ⟨mode₀, decl.type, none⟩)
          · have h2 := (pin_dropsTo (Ei := E) (cΓ_dropsTo (rs := fs) (dt_trans hd' hd₃) hF')) y
            have h3 : pin E₀ (cΓ (FlagOf TT Γ₀) fs Γ₄) y = pin E (cΓ (FlagOf TT Γ₀) fs Γ₃) y := by
              simp only [E₀, pin, pset, e, ↓ reduceIte, cΓ, h4 y e]
            rw [h3]
            exact h2
        have hX : ((cX L ρ TT Γ₀).bindLet decl.fvarId decl.value).DropsTo (cX L ρ TT Γ₄) := by
          refine xdt_trans (letX_dropsTo hi₀ hx hlet0 hd' hnr hnu') ?_
          rw [show cX L ρ TT Γ₄ = cX L ρ TT Γ₃ from
            cX_congr (setMode_dom hz) (setMode_tok hz hmt) fun _ _ => rfl]
          exact cX_dropsTo hd₃ fun q t h => (hi₁.ri q t h).1
        refine .let_ (by rw [pin_of_none hxE]; exact cΓ_none hx hxF)
          (cX_toks_none fun ⟨i, h, _⟩ => by rw [hx] at h; cases h)
          (pin_letTyped_proj (cΓ_letTyped hlet0 hi₀.hF hxF (fun h => hxrs (hi₀.fsub _ h)) hnr hnu')
            hv' hxE hE₀.parent hE₀.nonPtr)
          hdrop hwfT (.weaken (RcCtx.DropsTo.refl _) hwfT hX ?_)
        have hpi : pinInfo p decl.type n = ⟨(pinInfo p decl.type n).mode, decl.type, none⟩ := by
          unfold pinInfo; split <;> rfl
        split
        · rename_i hn1
          subst hn1
          have : E₀ = pset E decl.fvarId (pinInfo p decl.type 1) := by
            simp only [E₀, pinInfo, mode₀]; split <;> rfl
          rw [this]
          exact hres
        · rename_i hn1
          refine .inc (i := ⟨mode₀, decl.type, none⟩) (m := (pinInfo p decl.type n).mode)
            (pin_of_some (by simp [E₀, pset])) ?_ ?_ ?_ hobj (by omega) ?_
          · by_cases hpr' : decl.type.isPossibleRef = true
            · simp [mode₀, pinInfo, hpr']
            · simp only [mode₀, hpr', Bool.false_eq_true, ↓ reduceIte] at hm
              simp only [mode₀, pinInfo, hpr', Bool.false_eq_true, ↓ reduceIte]
              exact
                ⟨by unfold VarInfo.IsObj at hobj ⊢; exact hobj, hm.2.1, by first | rfl | trivial⟩
          · exact hpers
          · exact hchk
          · rw [pin_pset, set_set_ctx, ← hpi, ← pin_pset]; exact hres

theorem walk {out : Code .impure} (hv : decl.value = .reset n p h)
    : ∀ {suf suf' : List (CodeDecl .impure)} {zs : List (Nat × FVarId)},
      ESuf p suf suf' zs
        → ∀ E : FVarId → Option VarInfo,
          (∀ E',
              (∀ z, (E' z).isSome → (E z).isSome ∨ z ∈ zs.map (·.2))
                → (∀ z, (E z).isSome → (E' z).isSome) → (∀ z ∈ zs.map (·.2), (E' z).isSome)
                → GoalP S rt L rs ns fs TT ρ J J' p E' (.let decl k) out)
            → GoalP S rt L rs ns fs TT ρ J J' p E (suf.foldr attachCodeDecl (.let decl k))
              (suf'.foldr attachCodeDecl out)
  | _, _, _, .nil, E, hc => hc E (fun _ h => .inl h) (fun _ h => h) (by simp)
  | _, _, _, @ESuf.proj _ d ds ds' zs hd hs, E, hc => by
    cases d with
    | «let» decl' =>
      have hpv
          : (∃ i y h, decl'.value = .uproj i y h)
            ∨ ∃ n off y h, decl'.value = .sproj n off y h := by
        rcases decl' with ⟨x', bn', ty', v'⟩
        cases v' <;> simp only [IsSUProj] at hd <;> simp
      exact walk_proj hpv
        (fun Γ hc hl hr ht => esuf_p hv (.proj hd hs) Γ hc hl hr ht)
        (fun Γ hc hl hr ht => esuf_p hv hs Γ hc hl hr ht)
        (walk hv hs E hc)
    | _ => exact hd.elim
  | _, _, _, .keep hdv hs, E, hc =>
    walk_keep hdv
      (fun Γ hc hl hr ht => esuf_p hv (.keep hdv hs) Γ hc hl hr ht)
      (fun Γ hc hl hr ht => esuf_p hv hs Γ hc hl hr ht)
      (walk hv hs E hc)
  | _, _, _, @ESuf.erase _ decl' i h' n' c pe ds ds' zs hdv hs, E, hc => by
    have e
        : ((if n' == 1 then [] else [CodeDecl.inc decl'.fvarId (n' - 1) c pe]) ++ ds').foldr
            attachCodeDecl out
          = if n' = 1 then
              ds'.foldr attachCodeDecl out
            else
              .inc decl'.fvarId (n' - 1) c pe (ds'.foldr attachCodeDecl out) := by
      by_cases hn : n' = 1 <;> simp [hn, attachCodeDecl]
    show GoalP S rt L rs ns fs TT ρ J J' p E _ (.let decl' _)
    rw [e]
    refine walk_erase hdv
      (fun Γ hc hl hr ht => esuf_p hv (.erase hdv hs) Γ hc hl hr ht)
      (fun Γ hc hl hr ht => esuf_p hv hs Γ hc hl hr ht)
      (walk hv hs (pset E decl'.fvarId (pinInfo p decl'.type n')) fun E' h1 h2 h3 => hc E' ?_ ?_ ?_)
    · intro z hz
      rcases h1 z hz with h | h
      · simp only [pset] at h
        split at h
        · rename_i e; exact .inr (by simp [e])
        · exact .inl h
      · exact .inr (by simp only [List.map_cons, List.mem_cons]; exact .inr h)
    · intro z hz
      exact h2 z (by simp only [pset]; split <;> simp_all)
    · intro z hz
      simp only [List.map_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h2 _ (by simp [pset])
      · exact h3 z hz

end

end Lean.Compiler.LCNF.ERSpec
