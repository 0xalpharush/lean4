module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
Typed code whose `reset`s are placed right after an instruction that reads their target satisfies
`Code.SetsFollow` (`Code.ImpureTypedInv.setsFollow`), in particular typed code without `reset`s
(`Decl.setsFollow_of_preRC`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

mutual

/-- The targets of the `reset`s of `c` are in `P`. -/
def Code.ResetsIn (P : FVarId → Prop) : Code .impure → Prop
  | .let decl k => (∀ n y h, decl.value = .reset n y h → P y) ∧ Code.ResetsIn P k
  | .jp ⟨_, _, _, _, b⟩ k => Code.ResetsIn P b ∧ Code.ResetsIn P k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.ResetsIn P alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.ResetsIn P k
  | .jmp .. | .return .. | .unreach .. | .fun .. => True

def Alts.ResetsIn (P : FVarId → Prop) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ResetsIn P k ∧ Alts.ResetsIn P alts

end

mutual

/-- The `reset` targets of `c` are in `P`. -/
theorem Code.ResetsIn.resetTarget {P : FVarId → Prop}
    : ∀ {c : Code .impure} {y : FVarId}, Code.ResetsIn P c → Code.ResetTarget c y → P y
  | .let _ _, _, h, .inl ⟨n, hh, he⟩ => h.1 n _ hh he
  | .let _ k, _, h, .inr hr => Code.ResetsIn.resetTarget (c := k) h.2 hr
  | .jp ⟨_, _, _, _, b⟩ k, _, h, hr =>
    hr.elim (Code.ResetsIn.resetTarget (c := b) h.1 ·) (Code.ResetsIn.resetTarget (c := k) h.2 ·)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, h, hr =>
    Alts.ResetsIn.resetTarget (alts := alts) h hr
  | .oset _ _ _ k _, _, h, hr
  | .uset _ _ _ k _, _, h, hr
  | .sset _ _ _ _ _ k _, _, h, hr
  | .setTag _ _ k _, _, h, hr
  | .inc _ _ _ _ k _, _, h, hr
  | .dec _ _ _ _ _ k _, _, h, hr
  | .del _ k _, _, h, hr =>
    Code.ResetsIn.resetTarget (c := k) h hr
  | .jmp .., _, _, hr
  | .return .., _, _, hr
  | .unreach .., _, _, hr
  | .fun .., _, _, hr =>
    hr.elim

theorem Alts.ResetsIn.resetTarget {P : FVarId → Prop}
    : ∀ {alts : List (Alt .impure)} {y : FVarId},
      Alts.ResetsIn P alts → Alts.ResetTarget alts y → P y
  | [], _, _, hr => hr.elim
  | .ctorAlt _ k _ :: alts, _, h, hr
  | .default k :: alts, _, h, hr
  | .alt _ _ k _ :: alts, _, h, hr =>
    hr.elim (Code.ResetsIn.resetTarget (c := k) h.1 ·)
      (Alts.ResetsIn.resetTarget (alts := alts) h.2 ·)

end

/-- The variables that a `reset` right after `let _ := v` may reset. -/
def LetValue.PlaceOk : LetValue .impure → FVarId → Prop
  | .ctor .., _ => False
  | .reuse w _ _ _ _, x => x = w
  | _, _ => True

mutual

/--
Every `reset` of `c` resets a variable that the instruction before it may be reset after, skipping
other `reset`s: `p` for the `reset` at the start of `c`, any variable after a `reset`,
`LetValue.PlaceOk` after a `let`, the target and the value after an `sset` or `uset`, and any
variable at the start of a join point, its continuation and an alternative.
-/
def Code.ResetsPlaced (p : FVarId → Prop) : Code .impure → Prop
  | .let decl k =>
    match decl.value with
    | .reset _ x _ => p x ∧ Code.ResetsPlaced (fun _ => True) k
    | v => Code.ResetsPlaced (LetValue.PlaceOk v) k
  | .uset x _ y k _ | .sset x _ _ y _ k _ =>
    Code.ResetsPlaced (fun z => z = x ∨ z = y) k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.ResetsPlaced (fun _ => True) b ∧ Code.ResetsPlaced (fun _ => True) k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ResetsPlaced alts
  | .oset _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ =>
    Code.ResetsPlaced (fun _ => True) k
  | .jmp .. | .return .. | .unreach .. | .fun .. => True

def Alts.ResetsPlaced : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ResetsPlaced (fun _ => True) k ∧ Alts.ResetsPlaced alts

end

def Decl.ResetsPlaced (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ResetsPlaced (fun _ => True) c
  | .extern .. => True

theorem Code.resetsPlaced_let (p : FVarId → Prop) (decl : LetDecl .impure) (k : Code .impure)
    : Code.ResetsPlaced p (.let decl k)
      ↔ match decl.value with
        | .reset _ x _ => p x ∧ Code.ResetsPlaced (fun _ => True) k
        | v => Code.ResetsPlaced (LetValue.PlaceOk v) k :=
  Iff.rfl

theorem Code.ResetsPlaced.mono {p p' : FVarId → Prop} (hp : ∀ x, p x → p' x)
    : ∀ {c : Code .impure}, Code.ResetsPlaced p c → Code.ResetsPlaced p' c
  | .let decl k, h => by
    rw [Code.resetsPlaced_let] at h ⊢
    revert h
    split
    · exact fun h => ⟨hp _ h.1, h.2⟩
    · exact id
  | .jp ⟨_, _, _, _, _⟩ _, h
  | .cases ⟨_, _, _, ⟨_⟩⟩, h
  | .uset .., h
  | .sset .., h
  | .oset .., h
  | .setTag .., h
  | .inc .., h
  | .dec .., h
  | .del .., h
  | .jmp .., h
  | .return .., h
  | .unreach .., h
  | .fun .., h =>
    h

/-! ## `Code.SetsFollow` from the typing -/

theorem nextExclImpure_of_not
    {E : FVarId → Prop} {x : FVarId} {v : LetValue .impure} (hc : ∀ info as h, v ≠ .ctor info as h)
    (hr : ∀ w info u as h, v ≠ .reuse w info u as h) (hs : ∀ n z h, v ≠ .reset n z h)
    (y : FVarId)
    : ¬ LetValue.nextExclImpure E x v y := by
  rintro (⟨-, ⟨info, as, h, he⟩ | ⟨w, info, u, as, h, he⟩⟩ | ⟨n, z, h, he, -⟩)
  · exact hc _ _ _ he
  · exact hr _ _ _ _ _ he
  · exact hs _ _ _ he

mutual

/--
Typed code whose `reset`s are placed as `insertResetReuse` places them satisfies
`Code.SetsFollow`, if the `reset`s reset variables in `Z` and no set stores a variable in `Z`.
-/
theorem Code.ImpureTypedInv.setsFollow
    {st : ImpureStage} {S : Sigs} {Rt : FVarId → Prop} {rt : Expr} (Z : FVarId → Prop)
    : ∀ (c : Code .impure) {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {p : FVarId → Prop}
        {o : Option FVarId},
      Code.ImpureTypedInv st S Rt rt JK K E c → Code.ResetsPlaced p c → Code.ResetsIn Z c
        → (∀ y, Code.Stores y c → ¬ Z y) → (∀ b, E b → o = some b)
        → (∀ x, p x → Z x → (∀ b, E b → b = x) ∨ ∀ i, K x = some i → i.kind = .token)
        → Code.SetsFollow o c
  | .let ⟨x, bn, ty, v⟩ k, JK, K, E, p, o, h, hrp, hri, hst, hE, hJ => by
    simp only [Code.ImpureTypedInv] at h
    obtain ⟨hx, -, hv, -, -, -, hk⟩ := h
    have hst' : ∀ y, Code.Stores y k → ¬ Z y := hst
    rw [Code.setsFollow_let]
    rw [Code.resetsPlaced_let] at hrp
    obtain ⟨hri₁, hri₂⟩ := hri
    cases v
    case reset n z hh =>
      simp only at hrp
      simp only [LetValue.ImpureTypedInv] at hv
      have hz : ∀ b, E b → b = z := by
        rcases hJ z hrp.1 (hri₁ n z hh rfl) with h | h
        · exact h
        · obtain ⟨-, ⟨i, hi, hik, -⟩ | ⟨i, hi, hik, -⟩⟩ := hv <;> rw [h i hi] at hik <;> cases hik
      have hE' : ∀ b, ¬ LetValue.nextExclImpure E x (.reset n z hh) b := by
        rintro b (⟨-, ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, he⟩⟩ | ⟨n', z', h', he, hb, hne⟩)
        · cases he
        · cases he
        · cases he; exact hne (hz b hb)
      exact Code.ImpureTypedInv.setsFollow Z k hk hrp.2 hri₂ hst'
        (fun b hb => (hE' b hb).elim)
        (fun _ _ _ => .inl fun b hb => (hE' b hb).elim)
    case ctor info as hh =>
      simp only at hrp
      refine Code.ImpureTypedInv.setsFollow Z k hk hrp hri₂ hst' ?_ (fun _ h => h.elim)
      rintro b (⟨rfl, -⟩ | ⟨_, _, _, he, -⟩)
      · rfl
      · cases he
    case reuse w info u as hh =>
      simp only at hrp
      simp only [LetValue.ImpureTypedInv] at hv
      obtain ⟨-, ⟨i, hi, hik⟩, -⟩ := hv
      have hxw : w ≠ x := fun he => by rw [he, hx] at hi; cases hi
      refine Code.ImpureTypedInv.setsFollow Z k hk hrp hri₂ hst' ?_ ?_
      · rintro b (⟨rfl, -⟩ | ⟨_, _, _, he, -⟩)
        · rfl
        · cases he
      · rintro y rfl -
        refine .inr fun i' hi' => ?_
        simp only [KCtx.bind, KCtx.set_apply, hxw, ↓ reduceIte, hi, Option.some.injEq] at hi'
        subst hi'
        exact hik
    all_goals
      refine Code.ImpureTypedInv.setsFollow Z k hk
        (Code.ResetsPlaced.mono (p' := fun _ => True) (fun _ _ => trivial) hrp) hri₂ hst'
        (fun b hb => ?_)
        (fun _ _ _ => .inl fun b hb => ?_)
      all_goals
        exact (nextExclImpure_of_not (by intros; nofun) (by intros; nofun) (by intros; nofun) b
          hb).elim
  | .jp ⟨j, n, ps, t, b⟩ k, JK, K, E, p, o, h, hrp, hri, hst, hE, hJ => by
    simp only [Code.ImpureTypedInv] at h
    exact ⟨
      Code.ImpureTypedInv.setsFollow Z b h.2.2.2.1 hrp.1 hri.1
        (fun y hy => hst y (.inl hy))
        (fun _ h => h.elim)
        (fun _ _ _ => .inl fun _ h => h.elim),
      Code.ImpureTypedInv.setsFollow Z k h.2.2.2.2 hrp.2 hri.2
        (fun y hy => hst y (.inr hy))
        (fun _ h => h.elim)
        (fun _ _ _ => .inl fun _ h => h.elim)
    ⟩
  | .cases ⟨tn, rt', d, ⟨alts⟩⟩, JK, K, E, p, o, h, hrp, hri, hst, hE, hJ => by
    simp only [Code.ImpureTypedInv] at h
    obtain ⟨-, i, -, -, -, -, -, halts⟩ := h
    exact Alts.ImpureTypedInv.setsFollow Z alts halts hrp hri hst
  | .sset y _ _ _ _ k _, JK, K, E, p, o, h, hrp, hri, hst, hE, hJ
  | .uset y _ _ k _, JK, K, E, p, o, h, hrp, hri, hst, hE, hJ => by
    simp only [Code.ImpureTypedInv] at h
    first | obtain ⟨hy, -, -, -, -, -, hk⟩ := h | obtain ⟨hy, -, -, -, -, hk⟩ := h
    have ho := hE y hy
    refine ⟨ho, Code.ImpureTypedInv.setsFollow Z k hk hrp hri (fun w hw => hst w (.inr hw)) hE ?_⟩
    rintro w (rfl | rfl) hw
    · exact .inl fun b hb => by have := hE b hb; rw [ho] at this; cases this; rfl
    · exact absurd hw (hst w (.inl rfl))
  | .jmp .., _, _, _, _, _, _, _, _, _, _, _
  | .return .., _, _, _, _, _, _, _, _, _, _, _
  | .unreach _, _, _, _, _, _, _, _, _, _, _, _ =>
    trivial
  | .oset .., _, _, _, _, _, h, _, _, _, _, _
  | .setTag .., _, _, _, _, _, h, _, _, _, _, _
  | .inc .., _, _, _, _, _, h, _, _, _, _, _
  | .dec .., _, _, _, _, _, h, _, _, _, _, _
  | .del .., _, _, _, _, _, h, _, _, _, _, _
  | .fun .., _, _, _, _, _, h, _, _, _, _, _ => by
    simp only [Code.ImpureTypedInv] at h

theorem Alts.ImpureTypedInv.setsFollow
    {st : ImpureStage} {S : Sigs} {Rt : FVarId → Prop} {rt : Expr} (Z : FVarId → Prop)
    : ∀ (alts : List (Alt .impure)) {JK : JPreCtx} {K : KCtx} {d : FVarId} {rf : Bool},
      Alts.ImpureTypedInv st S Rt rt JK K (fun _ => False) d rf alts → Alts.ResetsPlaced alts
        → Alts.ResetsIn Z alts → (∀ y, Alts.Stores y alts → ¬ Z y)
        → Alts.SetsFollow alts
  | [], _, _, _, _, _, _, _, _ => trivial
  | .ctorAlt info k _ :: alts, JK, K, d, rf, h, hrp, hri, hst => by
    simp only [Alts.ImpureTypedInv] at h
    exact ⟨
      Code.ImpureTypedInv.setsFollow Z k h.1 hrp.1 hri.1
        (fun y hy => hst y (.inl hy))
        (fun _ h => h.elim)
        (fun _ _ _ => .inl fun _ h => h.elim),
      Alts.ImpureTypedInv.setsFollow Z alts h.2 hrp.2 hri.2 (fun y hy => hst y (.inr hy))
    ⟩
  | .default k :: alts, JK, K, d, rf, h, hrp, hri, hst => by
    simp only [Alts.ImpureTypedInv] at h
    exact ⟨
      Code.ImpureTypedInv.setsFollow Z k h.1 hrp.1 hri.1
        (fun y hy => hst y (.inl hy))
        (fun _ h => h.elim)
        (fun _ _ _ => .inl fun _ h => h.elim),
      Alts.ImpureTypedInv.setsFollow Z alts h.2 hrp.2 hri.2 (fun y hy => hst y (.inr hy))
    ⟩
  | .alt .. :: _, _, _, _, _, h, _, _, _ => by simp only [Alts.ImpureTypedInv] at h

end

mutual

theorem Code.resetsIn_bot_of_letValuesNoMemory
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.ResetsIn (fun _ => False) c
  | .let decl k, h => ⟨
    fun _ _ _ hv => by have : LetValue.NoMemory decl.value := h.1; rw [hv] at this; exact this.elim,
    Code.resetsIn_bot_of_letValuesNoMemory (c := k) h.2
  ⟩
  | .jp ⟨_, _, _, _, b⟩ k, h => ⟨
    Code.resetsIn_bot_of_letValuesNoMemory (c := b) h.2.1,
    Code.resetsIn_bot_of_letValuesNoMemory (c := k) h.2.2
  ⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.resetsIn_bot_of_letValuesNoMemory (alts := alts) h.2
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h =>
    Code.resetsIn_bot_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.resetsIn_bot_of_letValuesNoMemory
    : ∀ {alts : List (Alt .impure)},
      Alts.LetValuesNoMemory alts → Alts.ResetsIn (fun _ => False) alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => ⟨
    Code.resetsIn_bot_of_letValuesNoMemory (c := k) h.1,
    Alts.resetsIn_bot_of_letValuesNoMemory (alts := alts) h.2
  ⟩

end

mutual

theorem Code.resetsPlaced_of_resetsIn_bot {p : FVarId → Prop}
    : ∀ {c : Code .impure}, Code.ResetsIn (fun _ => False) c → Code.ResetsPlaced p c
  | .let decl k, h => by
    rw [Code.resetsPlaced_let]
    have hk := Code.resetsPlaced_of_resetsIn_bot (p := LetValue.PlaceOk decl.value) h.2
    have hk' := Code.resetsPlaced_of_resetsIn_bot (p := fun _ => True) h.2
    revert h
    split
    · rename_i n x hh hv; exact fun h => (h.1 n x hh hv).elim
    · exact fun _ => hk
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨Code.resetsPlaced_of_resetsIn_bot h.1, Code.resetsPlaced_of_resetsIn_bot h.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.resetsPlaced_of_resetsIn_bot h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .oset _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h =>
    Code.resetsPlaced_of_resetsIn_bot (c := k) h
  | .jmp .., _
  | .return .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.resetsPlaced_of_resetsIn_bot
    : ∀ {alts : List (Alt .impure)}, Alts.ResetsIn (fun _ => False) alts → Alts.ResetsPlaced alts
  | [], _ => trivial
  | .ctorAlt _ _ _ :: _, h
  | .default _ :: _, h
  | .alt _ _ _ _ :: _, h =>
    ⟨Code.resetsPlaced_of_resetsIn_bot h.1, Alts.resetsPlaced_of_resetsIn_bot h.2⟩

end

theorem Decl.setsFollow_of_preRC
    {st : ImpureStage} {S : Sigs} {d : Decl .impure} (ht : Decl.ImpureTypedInv st S d) (hp : Decl.PreRC d)
    : Decl.SetsFollow d := by
  rw [Decl.preRC_iff] at hp
  unfold Decl.ImpureTypedInv Decl.SetsFollow at *
  rcases hv : d.value with c | e <;> simp only [hv] at ht hp ⊢
  have hr := Code.resetsIn_bot_of_letValuesNoMemory hp.2
  exact Code.ImpureTypedInv.setsFollow
    (fun _ => False)
    c ht.2.1 (Code.resetsPlaced_of_resetsIn_bot (p := fun _ => True) hr) hr
    (fun _ _ h => h)
    (fun _ h => h.elim)
    (fun _ _ h => h.elim)

end Lean.Compiler.LCNF.Sem
