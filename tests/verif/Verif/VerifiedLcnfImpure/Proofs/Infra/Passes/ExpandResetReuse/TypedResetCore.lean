module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReset
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReset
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
The `reset` in the typing proof of the output of `expandResetReuse`: the join point that receives
the token, and the hot and cold paths after `isShared`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem Classical

theorem jumpsTo_of
    {X X' : TokCtx} {ji : JInfoTok} (h : X.JumpsTo ji) (ht : ∀ y, X'.toks y = X.toks y)
    (hf : ∀ y q j, ji.flds y = some (q, j) → X'.flds y = X.flds y)
    : X'.JumpsTo ji := ⟨
  fun t ti h' => by rw [ht t]; exact h.1 t ti h',
  fun y q j h' hq => by rw [hf y q j h']; exact h.2 y q j h' hq
⟩

/-! ## The hot path -/

/-- The hot path of a `reset` for the fields before `m`. -/
def fastCodeR (p : FVarId) (mask : Mask) (rj c : FVarId) (us : Nat → FVarId × Name) (m : Nat)
    : Code .impure :=
  (List.range m).foldl (init := .jmp rj #[.fvar p, .fvar c]) fun code idx =>
    if mask[idx]!.isSome then
      code
    else
      .let ⟨(us idx).1, (us idx).2, tobject, .oproj idx p⟩ (.dec (us idx).1 1 true false none code)

theorem resetFastF_eq {p : FVarId} {mask : Mask} {rj c : FVarId} {us : Nat → FVarId × Name}
    : resetFastF p mask rj c us = fastCodeR p mask rj c us mask.size :=
  rfl

theorem fastCodeR_succ
    {p : FVarId} {mask : Mask} {rj c : FVarId} {us : Nat → FVarId × Name} (m : Nat)
    : fastCodeR p mask rj c us (m + 1)
      = if mask[m]!.isSome then
          fastCodeR p mask rj c us m
        else
          .let ⟨(us m).1, (us m).2, tobject, .oproj m p⟩
            (.dec (us m).1 1 true false none (fastCodeR p mask rj c us m)) := by
  unfold fastCodeR; rw [List.range_succ, List.foldl_append]; rfl

theorem reset_fast
    {S : Sigs} {rt : Expr} {J : RcJCtxTok} {ji : JInfoTok} {G : List Nat} {tp fp : Param .impure}
    {Γ : RcCtx} {p rj c : FVarId} {mask : Mask} {us : Nat → FVarId × Name} {ty : Expr}
    (hJ : J rj = some ji) (hk : ji.kind = .reset G) (hps : ji.params.toList = [tp, fp])
    (hc : Γ c = some ⟨.nonref, uint8, none⟩) (hG : ∀ j < mask.size, j ∈ G)
    (hu : ∀ idx < mask.size,
      mask[idx]! = none
        → Γ (us idx).1 = none ∧ (us idx).1 ≠ c ∧ (us idx).1 ≠ p
          ∧ ∀ y q j, ji.flds y = some (q, j) → y ≠ (us idx).1)
    (hwf : Γ.WF) (hdrop : Γ.DropsTo ji.ctx)
    : ∀ m ≤ mask.size, ∀ (X : TokCtx) (G₀ : List Nat),
      X.toks p = some ⟨ty, none, G₀⟩ → (∀ j ∈ G₀, j < mask.size)
        → (∀ j < m, mask[j]! = none → j ∉ G₀) → X.bools c = some false
        → (X.setTok p none).JumpsTo ji
        → (∀ y k, ji.flds y = some (tp.fvarId, k) → X.flds y = some (p, k))
        → (∀ idx < mask.size, mask[idx]! = none → X.toks (us idx).1 = none)
        → RcTypedTok S rt J Γ X (fastCodeR p mask rj c us m)
  | 0, _, X, G₀, htp, hg, _, hb, hjt, hfl, _ =>
    .jmpReset hJ hk hps hc rfl hb
      (fun x hx => by
        cases hx
        exact ⟨_, htp, rfl, rfl, fun k hk' => hG k (hg k hk'), hjt, hfl⟩)
      (fun h => nomatch h)
      hdrop
  | m + 1, hm, X, G₀, htp, hg, hni, hb, hjt, hfl, hut => by
    rw [fastCodeR_succ]
    split
    · exact reset_fast hJ hk hps hc hG hu hwf hdrop m (by omega) X G₀ htp hg
        (fun j hj => hni j (by omega))
        hb hjt hfl hut
    · rename_i hsm
      have hmn : mask[m]! = none := by simpa using hsm
      obtain ⟨hu1, hu2, hu3, hu4⟩ := hu m (by omega) hmn
      refine .tokOproj rfl hu1 (hut m (by omega) hmn) htp rfl (hni m (by omega) hmn) rfl ?_
      have hpr : tobject.isPossibleRef = true := tobject_isPossibleRef
      have hb'
          : (Γ.bind (us m).1 tobject (.obj 1 false none)) (us m).1
            = some ⟨.obj 1 false none, tobject, none⟩ := by
        simp [RcCtx.bind, RcCtx.set, hpr]
      have hset : (Γ.bind (us m).1 tobject (.obj 1 false none)).set (us m).1 none = Γ := by
        funext y
        by_cases e : y = (us m).1
        · subst e; simp [RcCtx.set, hu1]
        · simp [RcCtx.bind, RcCtx.set, e]
      refine .dec (Γ₁ := (Γ.bind (us m).1 tobject (.obj 1 false none)).set (us m).1 none) (Γ₂ := Γ)
        hb' (by simp [RcCtx.consumeN, hpr, Mode.obj?]) (by rw [hset]; exact RcCtx.DropsTo.refl _)
        hwf
        (fun h => nomatch h)
        (fun h => nomatch h)
        (fun _ => Or.inl hpr)
        (fun _ h => nomatch h)
        ?_
      refine reset_fast (ty := ty) hJ hk hps hc hG hu hwf hdrop m (by omega) _ (m :: G₀)
        (by simp [TokCtx.setTok])
        (fun j hj => ?_)
        (fun j hj hjn hjm => ?_)
        ?_ ?_ ?_ ?_
      · simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · omega
        · exact hg j hj
      · simp only [List.mem_cons] at hjm
        rcases hjm with rfl | hjm
        · omega
        · exact hni j (by omega) hjn hjm
      · simpa [TokCtx.setTok, TokCtx.bindLet, TokCtx.setBool, TokCtx.setFld, Ne.symm hu2] using hb
      · refine jumpsTo_of hjt
          (fun y => by by_cases e : y = p <;> simp [TokCtx.setTok, e])
          fun y q j h => ?_
        have := hu4 y _ _ h
        simp [TokCtx.setTok, TokCtx.bindLet, TokCtx.setBool, TokCtx.setFld, this]
      · intro y k hy
        have := hu4 y _ _ hy
        simpa [TokCtx.setTok, TokCtx.bindLet, TokCtx.setBool, TokCtx.setFld, this] using hfl y k hy
      · intro idx hidx hmi
        have := (hu idx hidx hmi).2.2.1
        simpa [TokCtx.setTok, TokCtx.bindLet, TokCtx.setBool, TokCtx.setFld, this] using
          hut idx hidx hmi

/-! ## The cold path -/

/-- The entry after an `inc` by one. -/
def incI (i : VarInfo) : VarInfo :=
  match i.mode with
  | .obj k _ b => { i with mode := .obj (k + 1) false b }
  | _ => i

def incStepCtx : Option FVarId → RcCtx → RcCtx
  | some z, Γ => Γ.set z ((Γ z).map incI)
  | none, Γ => Γ

/-- The context after the `inc`s of the cold path for the entries of `l`. -/
def incAll (l : List (Option FVarId)) (Γ : RcCtx) : RcCtx := l.foldr incStepCtx Γ

theorem incAll_cons (o : Option FVarId) (l : List (Option FVarId)) (Γ : RcCtx)
    : incAll (o :: l) Γ = incStepCtx o (incAll l Γ) :=
  rfl

/-- An `inc` by one with `check` applies. -/
def Incable (i : VarInfo) : Prop := i.IsObj ∧ ((∃ k e b, i.mode = .obj k e b) ∨ i.mode = .nonref)

theorem incable_incI {i : VarInfo} (h : Incable i) : Incable (incI i) := by
  obtain ⟨ho, ⟨k, e, b, hm⟩ | hm⟩ := h
  · refine
      ⟨by unfold VarInfo.IsObj at ho ⊢; simp only [incI, hm]; exact ho, .inl ⟨k + 1, false, b, ?_⟩⟩
    simp [incI, hm]
  · simp only [incI, hm]; exact ⟨ho, .inr hm⟩

theorem incAll_incable
    {Γ : RcCtx} {z : FVarId} {i₀ : VarInfo} (hz : Γ z = some i₀) (hi : Incable i₀)
    : ∀ l, ∃ i, incAll l Γ z = some i ∧ Incable i
  | [] => ⟨i₀, hz, hi⟩
  | o :: l => by
    obtain ⟨i, h1, h2⟩ := incAll_incable hz hi l
    cases o with
    | none => exact ⟨i, h1, h2⟩
    | some z' =>
      by_cases e : z = z'
      · subst e
        exact ⟨incI i, by rw [incAll_cons]; simp [incStepCtx, RcCtx.set, h1], incable_incI h2⟩
      · exact ⟨i, by rw [incAll_cons]; simp [incStepCtx, RcCtx.set, e, h1], h2⟩

theorem slow_incs {S : Sigs} {rt : Expr} {J : RcJCtxTok} {X : TokCtx}
    : ∀ (l : List (Option FVarId)) (base : Code .impure) (Γ : RcCtx),
      (∀ z, some z ∈ l → ∃ i, Γ z = some i ∧ Incable i) → RcTypedTok S rt J (incAll l Γ) X base
        → RcTypedTok S rt J Γ X
          (l.foldl
            (fun code z? =>
              match z? with
              | some z => .inc z 1 true false code
              | none => code)
            base)
  | [], _, _, _, h => h
  | none :: l, base, Γ, hz, h => slow_incs l base Γ (fun z hm => hz z (List.mem_cons_of_mem _ hm)) h
  | some z :: l, base, Γ, hz, h => by
    refine slow_incs l _ Γ (fun z hm => hz z (List.mem_cons_of_mem _ hm)) ?_
    obtain ⟨i₀, h0, hi₀⟩ := hz z List.mem_cons_self
    obtain ⟨i, h1, ⟨ho, hm⟩⟩ := incAll_incable h0 hi₀ l
    have he
        : incAll (some z :: l) Γ = (incAll l Γ).set z (some { i with mode := (incI i).mode }) := by
      have : { i with mode := (incI i).mode } = incI i := by
        rcases i with ⟨im, ty, c⟩; cases im <;> rfl
      rw [this, incAll_cons]
      simp [incStepCtx, h1]
    refine .inc (i := i) (m := (incI i).mode) h1 ?_
      (fun h => nomatch h)
      (fun h => nomatch h)
      ho Nat.one_pos (he ▸ h)
    rcases hm with ⟨k, e, b, hm⟩ | hm
    · simp [hm, incI]
    · simp only [hm]; refine ⟨ho, trivial, ?_⟩; simp [incI, hm]

theorem reset_slow
    {S : Sigs} {rt : Expr} {J : RcJCtxTok} {X : TokCtx} {ji : JInfoTok} {G : List Nat}
    {tp fp : Param .impure} {p rj c : FVarId} {mask : Mask} {Γ Γ₁ Γ₂ : RcCtx} {ip : VarInfo}
    (hJ : J rj = some ji) (hk : ji.kind = .reset G) (hps : ji.params.toList = [tp, fp])
    (hinc : ∀ z, some z ∈ mask.toList → ∃ i, Γ z = some i ∧ Incable i)
    (hp : incAll mask.toList Γ p = some ip) (hpm : ∃ n e b, ip.mode = .obj n e b) (hpo : ip.IsObj)
    (hcons : (incAll mask.toList Γ).consumeN p 1 = some Γ₁) (hd : Γ₁.DropsTo Γ₂) (hwf : Γ₂.WF)
    (hc : Γ₂ c = some ⟨.nonref, uint8, none⟩) (hb : X.bools c = some true) (hjt : X.JumpsTo ji)
    (hd2 : Γ₂.DropsTo ji.ctx)
    : RcTypedTok S rt J Γ X (resetSlowF p mask rj c) := by
  unfold resetSlowF
  rw [← Array.foldl_toList]
  refine slow_incs mask.toList _ Γ hinc ?_
  obtain ⟨n, e, b, hm⟩ := hpm
  refine .dec (Γ₁ := Γ₁) (Γ₂ := Γ₂) hp (by rw [hm]; exact hcons) hd hwf
    (fun h => nomatch h)
    (fun h => nomatch h)
    (fun _ => hpo)
    (fun _ h => nomatch h)
    ?_
  exact .jmpReset hJ hk hps hc rfl hb (fun x hx => nomatch hx) (fun _ => ⟨rfl, hjt⟩) hd2

/-! ## Facts across the `reset` -/

section
variable
  {L : LetVals} {rs ns fs : List FVarId} {TT : TTMap} {ρ : FVarId → Option FVarId} {J : RcJCtx}
  {J' : RcJCtxTok}

theorem factsOf_par
    {Γ : RcCtx} {y q : FVarId} {j : Nat} {h : Purity.impure = Purity.impure}
    (hy : (Γ y).isSome) (hL : L y = some (.oproj j q h)) (hq : (Γ q).isSome)
    : factsOf L ρ Γ y = some (q, j) := by
  simp [factsOf, hy, hL, hq]

theorem factsOf_tok
    {Γ : RcCtx} {y q t : FVarId} {j : Nat} {h : Purity.impure = Purity.impure}
    (hy : (Γ y).isSome) (hL : L y = some (.oproj j q h)) (hq : (Γ q).isSome = false)
    (hρ : ρ q = some t) (ht : IsTok Γ t)
    : factsOf L ρ Γ y = some (t, j) := by
  simp [factsOf, hy, hL, hq, hρ, ht]

/-- Facts only differ in the renaming at parents out of scope whose tokens are not in scope. -/
theorem factsOf_rho
    {ρ' : FVarId → Option FVarId} {Γ : RcCtx}
    (h : ∀ q,
      (Γ q).isSome = false → ρ' q ≠ ρ q
        → (∀ t, ρ' q = some t → ¬ IsTok Γ t) ∧ (∀ t, ρ q = some t → ¬ IsTok Γ t))
    : factsOf L ρ' Γ = factsOf L ρ Γ := by
  funext y
  unfold factsOf
  split
  · split
    · rename_i j q hq hL
      split
      · rfl
      · rename_i hq'
        by_cases e : ρ' q = ρ q
        · rw [e]
        · obtain ⟨h1, h2⟩ := h q (by simpa using hq') e
          cases e1 : ρ' q <;> cases e2 : ρ q <;> simp_all
    · rfl
  · rfl

/-- A fact after the `reset` whose parent is not the token is one before it. -/
theorem facts_back
    {ρ' : FVarId → Option FVarId} {Γ₀ Γ'' : RcCtx} {t : FVarId}
    (hdom : ∀ y, y ≠ t → (Γ'' y).isSome → (Γ₀ y).isSome)
    (htok : ∀ y, y ≠ t → IsTok Γ'' y → IsTok Γ₀ y)
    (hρ : ∀ q t', ρ' q = some t' → t' ≠ t → ρ q = some t')
    (hri : ∀ q t', ρ q = some t' → Γ₀ q = none) (hLt : ∀ j q h, L t ≠ some (.oproj j q h))
    : ∀ y q j, factsOf L ρ' Γ'' y = some (q, j) → q ≠ t → factsOf L ρ Γ₀ y = some (q, j) := by
  intro y q j h hq
  obtain ⟨hy, q₀, h', hL, hc⟩ := factsOf_cases h
  have hyt : y ≠ t := by rintro rfl; exact hLt _ _ _ hL
  have hy₀ := hdom y hyt hy
  rcases hc with ⟨rfl, hq₀⟩ | ⟨hρ', ht⟩
  · exact factsOf_par hy₀ hL (hdom q hq hq₀)
  · have h1 := hρ q₀ q hρ' hq
    exact factsOf_tok hy₀ hL (by simp [hri q₀ q h1]) h1 (htok q hq ht)

theorem mem_binders_fast {p rj c : FVarId} {mask : Mask} {us : Nat → FVarId × Name}
    : ∀ m, ∀ idx < m, mask[idx]! = none → (us idx).1 ∈ Code.binders (fastCodeR p mask rj c us m)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, idx, hi, hn => by
    rw [fastCodeR_succ]
    split
    · rename_i hs
      have : idx ≠ m := by rintro rfl; rw [hn] at hs; cases hs
      exact mem_binders_fast m idx (by omega) hn
    · by_cases e : idx = m
      · subst e; simp [Code.binders]
      · simp only [Code.binders, List.mem_cons]; exact .inr (mem_binders_fast m idx (by omega) hn)

theorem nodup_somes
    : ∀ (l : List (Option FVarId)),
      (∀ (i j : Nat) (z : FVarId), l[i]? = some (some z) → l[j]? = some (some z) → i = j)
        → (l.filterMap id).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have ih :=
      nodup_somes l fun i j z h1 h2 => by
        have := h (i + 1) (j + 1) z (by simpa using h1) (by simpa using h2); omega
    cases a with
    | none => simpa using ih
    | some z =>
      simp only [List.filterMap_cons, id, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      obtain ⟨o, ho, ho'⟩ := List.mem_filterMap.1 hm
      subst ho'
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ho
      have := h 0 (j + 1) z rfl (by simpa using hj)
      omega

theorem incAll_pt {Γ : RcCtx} {y : FVarId}
    : ∀ {l : List (Option FVarId)},
      (l.filterMap id).Nodup → incAll l Γ y = if some y ∈ l then (Γ y).map incI else Γ y
  | [], _ => by simp [incAll]
  | o :: l, hnd => by
    rw [incAll_cons]
    cases o with
    | none =>
      simp only [List.filterMap_cons, id] at hnd
      simp [incStepCtx, incAll_pt hnd]
    | some z =>
      simp only [List.filterMap_cons, id, List.nodup_cons] at hnd
      have hz : some z ∉ l := fun hm => hnd.1 (List.mem_filterMap.2 ⟨_, hm, rfl⟩)
      by_cases e : y = z
      · subst e; simp [incStepCtx, RcCtx.set, incAll_pt hnd.2, hz]
      · simp [incStepCtx, RcCtx.set, e, incAll_pt hnd.2]

/-- Whether an entry holds references. -/
def isObjE : Option VarInfo → Bool
  | some ⟨.obj .., _, _⟩ => true
  | _ => false

theorem PinOk.incable {p : FVarId} {i : VarInfo} (h : PinOk p i) : Incable i := by
  rcases h with ⟨n, hm, hp⟩ | ⟨hm, -, ho⟩
  · exact ⟨.inl hp, .inl ⟨n, false, some [p], hm⟩⟩
  · exact ⟨ho, .inr hm⟩

/-- An erased projection with its count restored may be backed by `p` where the input is. -/
theorem dropPt_rebase
    {k : Nat} {bb : Option (List FVarId)} {ty : Expr} {p : FVarId} {o' : Option VarInfo}
    (h : DropPt (some ⟨.obj k false bb, ty, none⟩) o') (hb : bb = some [p] ∨ bb = none) (hk : 0 < k)
    : DropPt (some ⟨.obj k false (some [p]), ty, none⟩) o' := by
  cases o' with
  | none => simp only [DropPt] at h ⊢; omega
  | some i' =>
    simp only [DropPt] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, ?_⟩
    rcases i' with ⟨m', ty', c'⟩
    cases m' <;> simp only at h3 ⊢
    obtain ⟨h4, h5, h6⟩ := h3
    refine ⟨h4, h5, ?_⟩
    rcases h6 with rfl | h6
    · grind
    · exact .inr h6

/-- An erased projection that the output unbacks. -/
theorem dropPt_unback
    {k : Nat} {bb : Option (List FVarId)} {ty : Expr} {p : FVarId} {o' : Option VarInfo}
    (h : DropPt (some ⟨.obj k false bb, ty, none⟩) o') (hb : bb = some [p] ∨ bb = none)
    (hnp : ∀ i', o' = some i' → ∀ n e' ps, i'.mode = .obj n e' (some ps) → p ∉ ps)
    : DropPt (some ⟨.obj k false none, ty, none⟩) o' := by
  cases o' with
  | none => simp only [DropPt] at h ⊢; exact h
  | some i' =>
    have hnp' := hnp i' rfl
    simp only [DropPt] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, ?_⟩
    rcases i' with ⟨m', ty', c'⟩
    cases m' <;> simp only at h3 hnp' ⊢
    rename_i n' e' b'
    obtain ⟨h4, h5, h6⟩ := h3
    refine ⟨h4, h5, .inl ?_⟩
    rcases h6 with rfl | ⟨-, rfl⟩
    · rcases hb with rfl | rfl
      · exact absurd (List.mem_singleton_self p) (hnp' _ _ _ rfl)
      · rfl
    · rfl

theorem mkIfF_ctor
    {d : FVarId} {dt rt : Expr} {a b k : Code .impure} {info : CtorInfo}
    {h : Purity.impure = Purity.impure}
    (hm : Alt.ctorAlt info k h ∈ (Cases.alts (.mk dt.getAppFn.constName! rt d #[
      .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } b,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } a
    ])).toList)
    : (info.cidx = 0 ∧ k = b) ∨ (info.cidx = 1 ∧ k = a) := by
  simp [Cases.alts] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem mkIfF_default
    {d : FVarId} {dt rt : Expr} {a b k : Code .impure}
    (hm : Alt.default k ∈ (Cases.alts (.mk dt.getAppFn.constName! rt d #[
      .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } b,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } a
    ])).toList)
    : False := by
  simp [Cases.alts] at hm

theorem mask_lt {mask : Mask} {j : Nat} {o : Option FVarId} (h : mask[j]? = some o)
    : j < mask.size := by
  grind

theorem transfer_self {Γ : RcCtx} {x : FVarId} {ts : List (FVarId × Nat)}
    : RcCtx.transfer Γ x ts x = none := by
  simp [RcCtx.transfer]

theorem transfer_not
    {Γ : RcCtx} {x y : FVarId} {ts : List (FVarId × Nat)} (hyx : y ≠ x) (hy : y ∉ ts.map (·.1))
    : RcCtx.transfer Γ x ts y = Γ y := by
  grind [RcCtx.transfer]

theorem transfer_mem
    {Γ : RcCtx} {x y : FVarId} {ts : List (FVarId × Nat)} {m : Nat} {e : Bool}
    {b : Option (List FVarId)} {ty : Expr} {c : Option CtorInfo}
    (hyx : y ≠ x) (hy : y ∈ ts.map (·.1)) (h : Γ y = some ⟨.obj m e b, ty, c⟩)
    : RcCtx.transfer Γ x ts y = some ⟨.obj (m + 1) false none, ty, c⟩ := by
  simp [RcCtx.transfer, hyx, h, hy]

theorem transfer_wf
    {Γ : RcCtx} {x : FVarId} {ts : List (FVarId × Nat)} (hwf : Γ.WF)
    (hb : ∀ z iz m e' ps, Γ z = some iz → iz.mode = .obj m e' (some ps) → x ∈ ps → z ∈ ts.map (·.1))
    : (RcCtx.transfer Γ x ts).WF := by
  have hval
      : ∀ q j,
        Γ q = some j → j.IsLive → ¬ IsIgnoredTy j.ty → q ≠ x
          → ∃ j', RcCtx.transfer Γ x ts q = some j' ∧ j'.IsLive ∧ ¬ IsIgnoredTy j'.ty := by
    intro q j hq hl hig hqx
    rcases j with ⟨jm, jty, jc⟩
    cases jm with
    | obj m₁ e₁ b₁ =>
      by_cases hts : q ∈ ts.map (·.1)
      · grind [RcCtx.transfer, VarInfo.IsLive]
      · exact ⟨⟨.obj m₁ e₁ b₁, jty, jc⟩, by simp [RcCtx.transfer, hqx, hq, hts], hl, hig⟩
    | nonref => exact ⟨⟨.nonref, jty, jc⟩, by simp [RcCtx.transfer, hqx, hq], hl, hig⟩
    | persistent => exact ⟨⟨.persistent, jty, jc⟩, by simp [RcCtx.transfer, hqx, hq], hl, hig⟩
    | token => exact ⟨⟨.token, jty, jc⟩, by simp [RcCtx.transfer, hqx, hq], hl, hig⟩
  intro y i n e ps hy hm q hq
  have hyx : y ≠ x := by rintro rfl; simp [RcCtx.transfer] at hy
  cases hy0 : Γ y with
  | none => simp [RcCtx.transfer, hyx, hy0] at hy
  | some i₀ =>
    rcases i₀ with ⟨m₀, ty₀, c₀⟩
    cases m₀ with
    | obj m₁ e₁ b₁ =>
      by_cases hts : y ∈ ts.map (·.1)
      · simp [RcCtx.transfer, hyx, hy0, hts] at hy; subst hy; simp at hm
      · simp [RcCtx.transfer, hyx, hy0, hts] at hy
        subst hy
        simp only [Mode.obj.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        obtain ⟨j, hj, hl, hig⟩ := hwf y _ _ _ _ hy0 rfl q hq
        exact hval q j hj hl hig (by rintro rfl; exact hts (hb y _ _ _ _ hy0 rfl hq))
    | nonref | persistent | token => simp [RcCtx.transfer, hyx, hy0] at hy; subst hy; simp at hm

theorem pin_isSome {E : FVarId → Option VarInfo} {Γ : RcCtx} {y : FVarId} (h : (Γ y).isSome)
    : (pin E Γ y).isSome := by
  unfold pin; split <;> simp_all

theorem typed_reset_core
    {S : Sigs} {rt rt' : Expr} {decl : LetDecl .impure} {n : Nat} {p : FVarId}
    {h : Purity.impure = Purity.impure} {k k₂ : Code .impure} {zs : List (Nat × FVarId)}
    {mask : Mask} {rj : FVarId} {rjbn : Name} {f : FVarId} {fbn : Name} {c : FVarId} {cbn : Name}
    {us : Nat → FVarId × Name} {E : FVarId → Option VarInfo} (hv : decl.value = .reset n p h)
    (hmask : MaskOk n mask zs) (hdomE : ∀ z, (E z).isSome ↔ z ∈ zs.map (·.2))
    (hzL : ∀ i z, (i, z) ∈ zs → ∃ h', L z = some (.oproj i p h'))
    (ih : ∀ (TT' : TTMap) (ρ' : FVarId → Option FVarId),
      TT'.toT = TT.toT.set decl.fvarId (some (p, f)) → Goal S rt L rs ns fs TT' ρ' J J' k k₂)
    : GoalP S rt L rs ns fs TT ρ J J' p E (.let decl k)
      (.jp
        ⟨
          rj,
          rjbn,
          #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
          rt',
          k₂
        ⟩
        (.let ⟨c, cbn, uint8, .isShared p⟩
          (mkIfF c uint8 rt' (resetSlowF p mask rj c) (resetFastF p mask rj c us)))) := by
  intro Γ hi ht hE
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  have hE₀ := hE.drop hd
  cases hh with
  | deadEnd hde =>
    rw [hv] at hde
    refine hi.pout_weaken hE hd hw (nonPtr_back (RcCtx.DropsTo.refl _) hde) ?_
    exact .jpDead (hi₀.fresh rj (by simp [Code.binders])).2.1 (.deadEnd (hE₀.pin_nonPtr hde))
  | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
    have hlet0 := hlet
    rw [hv] at hlet
    cases hlet with
    | @reset _ _ _ ip m e b Γ₁ hty hpi hm hcons =>
      have hpr : ip.ty.isPossibleRef = true := hi₀.cons.ref p ip hpi (by simp [VarInfo.IsRef, hm])
      refine hi.pout_weaken hE hd hw
        ⟨
          ip,
          hpi,
          by simp [VarInfo.IsLive, hm],
          isObjTy_of_possibleRef hpr,
          not_ignored_of_possibleRef hpr
        ⟩
        ?_
      -- binders
      generalize hM
          : Code.let ⟨c, cbn, uint8, .isShared p⟩
              (mkIfF c uint8 rt' (resetSlowF p mask rj c) (resetFastF p mask rj c us))
            = M
        at hi₀ hE₀ ⊢
      have hBM : Code.binders M = c :: Code.binders (resetFastF p mask rj c us) := by
        rw [← hM]; simp [Code.binders, binders_mkIfF, resetSlowF_binders]
      have hB
          : ∀ x,
            x ∈ Code.binders (.jp
                ⟨
                  rj,
                  rjbn,
                  #[
                    ⟨decl.fvarId, decl.binderName, tobject, false⟩,
                    ⟨f, fbn, uint8, false⟩
                  ],
                  rt',
                  k₂
                ⟩
                M)
              ↔ x = rj ∨ x = decl.fvarId ∨ x = f ∨ x ∈ Code.binders k₂ ∨ x ∈ Code.binders M := by
        intro x; simp [binders_jp]
      have hnd := hi₀.nd
      rw [binders_jp] at hnd
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, List.mem_append, not_or, List.nodup_append]
        at hnd
      have hndi := hi₀.ndi
      simp only [Code.binders, List.nodup_cons] at hndi
      have hfr
          : ∀ x,
            x = rj ∨ x = decl.fvarId ∨ x = f ∨ x ∈ Code.binders k₂ ∨ x ∈ Code.binders M
              → Γ₀ x = none ∧ J' x = none
                ∧ (∀ j ji, J' j = some ji → ji.ctx x = none ∧ ji.toks x = none) ∧ ¬ FlagOf TT Γ₀ x
                ∧ E x = none := fun x hx => ⟨
        (hi₀.fresh x ((hB x).2 hx)).1,
        (hi₀.fresh x ((hB x).2 hx)).2.1,
        (hi₀.fresh x ((hB x).2 hx)).2.2,
        hi₀.notFlag ((hB x).2 hx),
        hE₀.none1 ((hB x).2 hx)
      ⟩
      obtain ⟨⟨hrjt, hrjf, hrjk, hrjM⟩, ⟨htf, htk₂, htM⟩, ⟨hfk₂, hfM⟩, hndk₂, hndM, hk₂M⟩ := hnd
      -- the contexts around the `reset`
      have htb : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
      have hxp : decl.fvarId ≠ p := fun e => by rw [e, hpi] at hx; cases hx
      have hxrs : decl.fvarId ∉ rs := by have := hi₀.rsok.1; rw [hv] at this; exact this
      have hΓ1
          : Γ₁ = Γ₀.set p ((Mode.obj? m b).map fun md => (⟨md, ip.ty, ip.ctor?⟩ : VarInfo)) := by
        rcases ip with ⟨im, ity, ic⟩
        simp only at hm
        subst hm
        simp [RcCtx.consume, RcCtx.consumeN, hpi] at hcons
        exact hcons.symm
      have hΓ1y : ∀ y, y ≠ p → Γ₁ y = Γ₀ y := by intro y e; rw [hΓ1]; simp [RcCtx.set, e]
      have hΓ'y
          : ∀ y, y ≠ decl.fvarId → (Γ₁.bind decl.fvarId decl.type .token) y = Γ₁ y := fun y e => by
        simp [RcCtx.bind, RcCtx.set, e]
      have hΓ't
          : (Γ₁.bind decl.fvarId decl.type .token) decl.fvarId
            = some ⟨.token, decl.type, none⟩ := by
        simp [RcCtx.bind, RcCtx.set, hty]
      have htok'' : ∀ y, IsTok Γ'' y ↔ y = decl.fvarId ∨ IsTok Γ₀ y := by
        intro y
        rw [← dt_tok hd' y]
        by_cases e : y = decl.fvarId
        · subst e; simp [IsTok, hty]
        · simp only [e, false_or]
          unfold IsTok
          rw [hΓ'y y e]
          by_cases ep : y = p
          · subst ep
            constructor
            · rintro ⟨i, h1, h2⟩
              rw [hΓ1] at h1
              simp only [RcCtx.set, ↓ reduceIte, Option.map_eq_some_iff] at h1
              obtain ⟨md, h3, rfl⟩ := h1
              unfold Mode.obj? at h3
              split at h3 <;> simp_all
            · rintro ⟨i, h1, h2⟩; rw [hpi] at h1; cases h1; rw [hm] at h2; cases h2
          · rw [hΓ1y y ep]
      have htok''t : IsTok Γ'' decl.fvarId := (htok'' _).2 (.inl rfl)
      have hnone'' : ∀ y, y ≠ decl.fvarId → Γ₀ y = none → Γ'' y = none := by
        intro y e h0
        apply hd'.weak.dom
        rw [hΓ'y y e]
        by_cases ep : y = p
        · subst ep; rw [hpi] at h0; cases h0
        · rw [hΓ1y y ep]; exact h0
      have hdom'' : ∀ y, y ≠ decl.fvarId → (Γ'' y).isSome → (Γ₀ y).isSome := by
        intro y e hy
        cases e0 : Γ₀ y with
        | none => rw [hnone'' y e e0] at hy; cases hy
        | some _ => rfl
      -- the garbage and the renaming after the `reset`
      obtain ⟨G, hG⟩ : ∃ G : List Nat, G = if Γ'' p = none then List.range n else [] := ⟨_, rfl⟩
      obtain ⟨ρ', hρ'⟩
          : ∃ ρ' : FVarId → Option FVarId,
            ρ' = fun q => if Γ'' p = none ∧ q = p then some decl.fvarId else ρ q :=
        ⟨_, rfl⟩
      have hρp : ρ p = none := by
        cases e : ρ p with
        | none => rfl
        | some t' => have := (hi₀.ri p t' e).1; rw [hpi] at this; cases this
      have hρsub : ∀ q t', ρ q = some t' → ρ' q = some t' := by
        intro q t' hq
        subst hρ'
        by_cases e : q = p
        · subst e; rw [hρp] at hq; cases hq
        · simp [e, hq]
      have hρ'case
          : ∀ q t', ρ' q = some t' → (q = p ∧ t' = decl.fvarId ∧ Γ'' p = none) ∨ ρ q = some t' := by
        intro q t' hq
        subst hρ'
        simp only at hq
        split at hq
        · rename_i hc; cases hq; exact .inl ⟨hc.2, rfl, hc.1⟩
        · exact .inr hq
      have hρback : ∀ q t', ρ' q = some t' → t' ≠ decl.fvarId → ρ q = some t' := by
        intro q t' hq ht'
        rcases hρ'case q t' hq with ⟨-, rfl, -⟩ | h'
        · exact absurd rfl ht'
        · exact h'
      obtain ⟨TT', hTT'⟩ : ∃ TT' : TTMap, TT' = TT.set decl.fvarId (some ⟨p, f, G, n⟩) := ⟨_, rfl⟩
      have hTT't : TT' decl.fvarId = some ⟨p, f, G, n⟩ := by simp [hTT']
      have hTT'o : ∀ t', t' ≠ decl.fvarId → TT' t' = TT t' := fun t' e => by
        simp [hTT', e]
      -- the invariant of the body of the join point
      have hsubk₂ : (Code.binders k₂).Sublist (Code.binders (.jp
          ⟨rj, rjbn, #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
            rt', k₂⟩ M)) := by
        simp only [Code.binders, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        exact ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)).trans
          ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))
      have hInv : Inv L rs ns fs TT' ρ' J J' Γ'' k k₂ :=
        hi₀.step (· = decl.fvarId) (by simp [Code.binders]) hsubk₂ (fun _ h => h) (fun _ _ h => h)
          (fun y hy => hnone'' y hy) (fun y hy => by subst hy; exact ⟨htb, hndi.1⟩)
          (fun y hy => by subst hy; exact ⟨(hB _).2 (.inr (.inl rfl)), htk₂⟩)
          hi₀.lets.2 hi₀.annot hi₀.rsok.2 hi₀.rsz.2 hwf
          ((cons_letTyped hi₀.cons hlet0 hi₀.lets.1 fun h => absurd h hxrs).weak hd'.weak)
          ((hi₀.noShape.bind_off hlet0.weak fun h => hxrs (hi₀.fsub _ h)).weak hd'.weak)
          (fun t' r ht' hr => by
            by_cases e : t' = decl.fvarId
            · subst e; rw [hTT't] at hr; cases hr; have := hi₀.rsz.1; rw [hv] at this; exact this
            · rw [hTT'o t' e] at hr; exact (hi₀.sized t' r (((htok'' t').1 ht').resolve_left e) hr).2)
          (fun t' ht' => by
            by_cases e : t' = decl.fvarId
            · subst e; rw [hTT't]; rfl
            · rw [hTT'o t' e]; exact hi₀.toks t' (((htok'' t').1 ht').resolve_left e))
          (fun t' ht' j q h' hL => by
            by_cases e : t' = decl.fvarId
            · subst e; rw [hi₀.lets.1, hv] at hL; cases hL
            · exact hi₀.tokL t' (((htok'' t').1 ht').resolve_left e) j q h' hL)
          (fun t' r ht' hr => by
            by_cases e : t' = decl.fvarId
            · subst e; rw [hTT't] at hr; cases hr
              by_cases hA : Γ'' p = none
              · exact .inl ⟨by simp [hρ', hA], by simp [hG, hA]⟩
              · exact .inr (by simp [hG, hA])
            · rw [hTT'o t' e] at hr
              rcases hi₀.ab t' r (((htok'' t').1 ht').resolve_left e) hr with ⟨h1, h2⟩ | h1
              · exact .inl ⟨hρsub _ _ h1, h2⟩
              · exact .inr h1)
          (fun q t' hq => by
            rcases hρ'case q t' hq with ⟨rfl, rfl, hA⟩ | hq'
            · refine ⟨hA, fun hm' => ?_⟩
              have := hi₀.bfresh q (by simp [Code.binders, hm']); rw [hpi] at this; cases this
            · obtain ⟨h1, h2⟩ := hi₀.ri q t' hq'
              exact ⟨hnone'' q (fun e' => h2 (e' ▸ htb)) h1, fun hm' => h2 (by simp [Code.binders, hm'])⟩)
          (fun y i j q h' hy hL hm' => by
            have hyt : y ≠ decl.fvarId := by rintro rfl; rw [hi₀.lets.1, hv] at hL; cases hL
            obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 (hdom'' y hyt (by simp [hy]))
            exact hi₀.pe y i₀ j q h' hi₀' hL (by simp [Code.binders, hm']))
          (fun t' r hr => by
            by_cases e : t' = decl.fvarId
            · subst e; rw [hTT't] at hr; cases hr
              exact ⟨hnone'' f (Ne.symm htf) (hfr f (.inr (.inr (.inl rfl)))).1, hfk₂⟩
            · rw [hTT'o t' e] at hr
              obtain ⟨h1, h2⟩ := hi₀.flag t' r hr
              exact ⟨hnone'' r.f (fun e' => h2 ((hB _).2 (.inr (.inl e')))) h1,
                fun hm' => h2 ((hB _).2 (.inr (.inr (.inr (.inl hm')))))⟩)
          (fun j ji hJ hc' ht' => by
            have hjt : ji.ctx decl.fvarId = none := hi₀.jdom j ji hJ _ htb
            have htt : ∀ t', IsTok ji.ctx t' → TT' t' = TT t' := fun t' h' =>
              hTT'o t' (by rintro rfl; obtain ⟨_, h2, _⟩ := h'; rw [hjt] at h2; cases h2)
            obtain ⟨fs₀, hfs₀, hj⟩ :=
              hi₀.jrel j ji hJ hc' fun t' h' => by rw [← htt t' h']; exact ht' t' h'
            refine ⟨fs₀, hfs₀, ?_⟩
            rw [hj, convJI_congr htt]
            have hf : factsOf L ρ' ji.ctx = factsOf L ρ ji.ctx :=
              factsOf_rho fun q _ hne => by
                subst hρ'; simp only at hne
                split at hne
                · rename_i hc; obtain ⟨hA, rfl⟩ := hc
                  refine ⟨fun t' ht'' => ?_, fun t' ht'' => by rw [hρp] at ht''; cases ht''⟩
                  simp only [hA, and_true, ↓ reduceIte, Option.some.injEq] at ht''
                  subst ht''; rintro ⟨_, h2, _⟩; rw [hjt] at h2; cases h2
                · exact absurd rfl hne
            simp only [convJI, hf]; rfl)
          (fun t' r hr => by
            by_cases e : t' = decl.fvarId
            · subst e
              refine ⟨hndi.1, fun i hi' => ?_⟩
              obtain ⟨i₁, h1, h2⟩ := htok''t; rw [hi'] at h1; cases h1; exact h2
            · rw [hTT'o t' e] at hr
              obtain ⟨h1, h2⟩ := hi₀.ttok t' r hr
              refine ⟨fun hm' => h1 (by simp [Code.binders, hm']), fun i hi' => ?_⟩
              obtain ⟨i₀, h3, -, -, -, h4⟩ := dt_back hd' hi'
              rw [hΓ'y t' e] at h3
              have htp : t' ≠ p := by rintro rfl; have := h2 ip hpi; rw [hm] at this; cases this
              rw [hΓ1y t' htp] at h3
              exact h4.2 (h2 i₀ h3))
          (fun q t' hq hm' => by
            rcases hρ'case q t' hq with ⟨-, rfl, -⟩ | hq'
            · exact hndi.1 hm'
            · exact hi₀.rng q t' hq' (by simp [Code.binders, hm']))
      have hres := ih TT' ρ' (by rw [hTT', TTMap.toT_set]; rfl) Γ'' hInv hk
      -- the join point of the token
      have hfx := hfr decl.fvarId (.inr (.inl rfl))
      have hff := hfr f (.inr (.inr (.inl rfl)))
      have htokt : ∀ y, IsTok (Γ''.set decl.fvarId none) y ↔ IsTok Γ₀ y := by
        intro y
        by_cases e : y = decl.fvarId
        · subst e
          simp only [IsTok, RcCtx.set, ↓ reduceIte, reduceCtorEq, false_and, exists_false,
            false_iff]
          rintro ⟨_, h1, _⟩
          rw [hx] at h1
          cases h1
        · simp only [IsTok, RcCtx.set, e, ↓ reduceIte]
          exact (htok'' y).trans (or_iff_right e)
      have hwft : (Γ''.set decl.fvarId none).WF :=
        wf_set_none hwf fun y i n' e' ps hy hmy hm' => by
          obtain ⟨j, hj, hl, -⟩ := hwf y i n' e' ps hy hmy _ hm'
          obtain ⟨j', hj', hm''⟩ := htok''t
          rw [hj] at hj'
          cases hj'
          simp [VarInfo.IsLive, hm''] at hl
      let F₀ := FlagOf TT Γ₀
      let ji : JInfoTok := {
        params := #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩]
        ctx := cΓ F₀ fs (Γ''.set decl.fvarId none)
        backs := fun _ => []
        toks := (cX L ρ TT Γ₀).toks
        flds := factsOf L ρ' Γ''
        kind := .reset G
      }
      have hF'' : ∀ y, FlagOf TT' Γ'' y ↔ y = f ∨ F₀ y := by
        intro y
        constructor
        · rintro ⟨t', r, ht', hr, rfl⟩
          by_cases e : t' = decl.fvarId
          · subst e; rw [hTT't] at hr; cases hr; exact .inl rfl
          · rw [hTT'o t' e] at hr; exact .inr ⟨t', r, ((htok'' t').1 ht').resolve_left e, hr, rfl⟩
        · rintro (rfl | ⟨t', r, ht', hr, rfl⟩)
          · exact ⟨_, _, htok''t, hTT't, rfl⟩
          · have e : t' ≠ decl.fvarId := by
              rintro rfl; obtain ⟨_, h1, _⟩ := ht'; rw [hx] at h1; cases h1
            exact ⟨t', r, (htok'' t').2 (.inr ht'), by rw [hTT'o t' e]; exact hr, rfl⟩
      have hbodyCtx : ji.bodyCtx = oΓ TT' fs Γ'' := by
        have : ji.bodyCtx = (cΓ F₀ fs (Γ''.set decl.fvarId none)).bind f uint8 .nonref := rfl
        rw [this]
        funext y
        by_cases ey : y = f
        · subst ey
          have h0 : Γ'' y = none := hnone'' y (Ne.symm htf) hff.1
          simp only [RcCtx.bind, RcCtx.set, ↓ reduceIte, oΓ]
          rw [cΓ_flag h0 ((hF'' y).2 (.inl rfl))]
          simp [flagInfo]
        · by_cases et : y = decl.fvarId
          · subst et
            obtain ⟨i₁, h1, h2⟩ := htok''t
            simp only [RcCtx.bind, RcCtx.set, ey, ↓ reduceIte, oΓ]
            rw [cΓ_tok h1 (by rw [h2]; rfl), cΓ_none (by simp [RcCtx.set]) hfx.2.2.2.1]
          · simp only [RcCtx.bind, RcCtx.set, ey, ↓ reduceIte, oΓ]
            unfold cΓ
            simp only [RcCtx.set, et, ↓ reduceIte]
            cases Γ'' y with
            | some _ => rfl
            | none =>
              have : F₀ y ↔ FlagOf TT' Γ'' y := by rw [hF'' y]; exact (or_iff_right ey).symm
              simp only [this]
      have hbodyTok : ji.bodyTokCtx = cX L ρ' TT' Γ'' := by
        have : ji.bodyTokCtx
            = {
              toks := fun y =>
                if y = decl.fvarId then
                  some ⟨tobject, some f, G⟩
                else
                  (cX L ρ TT Γ₀).toks y
              flds := factsOf L ρ' Γ''
            } :=
          rfl
        rw [this]
        simp only [cX]
        congr 1
        funext y
        by_cases e : y = decl.fvarId
        · subst e; simp [htok''t, hTT't]
        · simp only [e, ↓ reduceIte, hTT'o y e]
          by_cases ht' : IsTok Γ₀ y
          · simp [ht', (htok'' y).2 (.inr ht')]
          · have : ¬ IsTok Γ'' y := fun h' => ht' (((htok'' y).1 h').resolve_left e)
            simp [ht', this]
      have hjiWF : ji.WF :=
        JInfoTok.wf_of_cΓ hwft
          (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact ⟨cΓ_none (by simp) hfx.2.2.2.1,
                cX_toks_none (L := L) (ρ := ρ) fun ⟨_, h1, _⟩ => by rw [hx] at h1; cases h1⟩
            · exact ⟨cΓ_none (by simp [Ne.symm htf, hnone'' f (Ne.symm htf) hff.1]) hff.2.2.2.1,
                cX_toks_none (L := L) (ρ := ρ) fun ⟨_, h1, _⟩ => by rw [hff.1] at h1; cases h1⟩)
          (fun q hq hb => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                             rcases hq with rfl | rfl <;> simp at hb)
          ⟨_, _, rfl, htf, rfl, rfl, tobject_isPossibleRef, rfl⟩
          (fun t' r ht' hr => by
            have e : t' ≠ decl.fvarId := by
              rintro rfl; obtain ⟨_, h2, _⟩ := ht'; rw [hx] at h2; cases h2
            obtain ⟨i₁, h2, h3⟩ := (htok'' t').2 (.inr ht')
            obtain ⟨h4, h5⟩ := hi₀.flag t' r hr
            have hrt : r.f ≠ decl.fvarId := fun e' => h5 ((hB _).2 (.inr (.inl e')))
            exact ⟨⟨i₁, by simp [e, h2], h3⟩, by simp [hrt, hnone'' r.f hrt h4],
              ⟨t', r, ht', hr, rfl⟩⟩)
          (fun y j q₀ h' hy hL => by
            have hyt : y ≠ decl.fvarId := by rintro rfl; rw [hi₀.lets.1, hv] at hL; cases hL
            obtain ⟨iy, hiy⟩ := Option.isSome_iff_exists.1 hy
            refine ⟨iy, by simp [hyt, hiy], ?_⟩
            cases e' : iy.mode.isTok
            · rfl
            · exact absurd hL (hInv.tokL y (tok_of_tokMode hiy e') j q₀ h'))
          (fun q hq hqp => by
            have eq : q ≠ decl.fvarId := fun e => hqp (by simp [e])
            obtain ⟨iq, hiq⟩ := Option.isSome_iff_exists.1 hq
            refine ⟨iq, by simp [eq, hiq], fun e' => ?_⟩
            have ht0 := ((htok'' q).1 (tok_of_tokMode hiq e')).resolve_left eq
            exact ⟨ht0, hi₀.toks q ht0⟩)
          (fun y q j h1 hq => by
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact ⟨G, _, _, rfl, rfl, rfl⟩
            · exfalso
              obtain ⟨-, _, _, _, hc⟩ := factsOf_cases h1
              have h0 : Γ'' q = none := hnone'' q (Ne.symm htf) hff.1
              rcases hc with ⟨rfl, h2⟩ | ⟨-, h2⟩
              · rw [h0] at h2; cases h2
              · rcases (htok'' q).1 h2 with e' | ⟨_, h3, _⟩
                · exact htf e'.symm
                · rw [hff.1] at h3; cases h3)
      have hXt : (cX L ρ TT Γ₀).toks decl.fvarId = none :=
        cX_toks_none fun ⟨_, h1, _⟩ => by rw [hx] at h1; cases h1
      have hXf : (cX L ρ TT Γ₀).toks f = none :=
        cX_toks_none fun ⟨_, h1, _⟩ => by rw [hff.1] at h1; cases h1
      refine RcTypedTok.jp ji (hfr rj (.inl rfl)).2.1 rfl ?_ ?_ (fun t' h' => h') hjiWF ?_ ?_ ?_
      · intro y hy
        rcases cΓ_isSome hy with ⟨i, hi', hnt⟩ | ⟨-, hf'⟩
        · have hyt : y ≠ decl.fvarId := by rintro rfl; simp [RcCtx.set] at hi'
          simp only [RcCtx.set, hyt, ↓ reduceIte] at hi'
          obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 (hdom'' y hyt (by simp [hi']))
          have : i₀.mode.isTok = false := by
            cases e' : i₀.mode.isTok
            · rfl
            · obtain ⟨i₂, h2, h3⟩ := (htok'' y).2 (.inr (tok_of_tokMode hi₀' e'))
              rw [hi'] at h2
              cases h2
              rw [h3] at hnt
              cases hnt
          exact pin_isSome (by simp [oΓ, cΓ_some hi₀' this])
        · have h5 := cΓ_flag (F := FlagOf TT Γ₀) (rs := fs) (hi₀.hF y hf') hf'
          exact pin_isSome (by simp only [oΓ, h5]; rfl)
      · intro y i i' h1 h2; exact iff_of_false (cΓ_notTok h1) (pin_notTok hE₀.ok h2)
      · intro q hq
        obtain rfl | rfl
            : q = ⟨decl.fvarId, decl.binderName, tobject, false⟩ ∨ q = ⟨f, fbn, uint8, false⟩ := by
          simpa [FunDecl.params] using hq
        · exact ⟨by rw [pin_of_none hfx.2.2.2.2]; exact cΓ_none hx hfx.2.2.2.1, hXt⟩
        · exact ⟨by rw [pin_of_none hff.2.2.2.2]; exact cΓ_none hff.1 hff.2.2.2.1, hXf⟩
      · rw [hbodyCtx, hbodyTok]; exact hres
      -- the continuation: `isShared` and the two paths
      subst hM
      let J'' : RcJCtxTok := fun i => if i = rj then some ji else J' i
      have hJ'' : J'' rj = some ji := by simp [J'']
      have hcM
          : c ∈ Code.binders (Code.let ⟨c, cbn, uint8, .isShared p⟩
            (mkIfF c uint8 rt' (resetSlowF p mask rj c) (resetFastF p mask rj c us))) := by
        rw [hBM]; exact List.mem_cons_self
      have hfc := hfr c (.inr (.inr (.inr (.inr hcM))))
      have hcp : c ≠ p := fun e' => by have := hfc.1; rw [e', hpi] at this; cases this
      have hct : c ≠ decl.fvarId := fun e' => htM (e' ▸ hcM)
      have hc'' : Γ'' c = none := hnone'' c hct hfc.1
      have hfx' : ¬ F₀ decl.fvarId := hfx.2.2.2.1
      have hpF : ¬ F₀ p := fun h' => by have := hi₀.hF p h'; rw [hpi] at this; cases this
      have hXc : (cX L ρ TT Γ₀).toks c = none :=
        cX_toks_none fun ⟨_, h1, _⟩ => by rw [hfc.1] at h1; cases h1
      have hXp : (cX L ρ TT Γ₀).toks p = none :=
        cX_toks_none fun ⟨_, h1, h2⟩ => by rw [hpi] at h1; cases h1; rw [hm] at h2; cases h2
      -- the contexts before and after the `reset`, converted
      have hF' : ∀ y, F₀ y → (Γ₁.bind decl.fvarId decl.type .token) y = none := by
        intro y hy
        have hyt : y ≠ decl.fvarId := fun e' => hfx' (e' ▸ hy)
        have hyp : y ≠ p := fun e' => hpF (e' ▸ hy)
        rw [hΓ'y y hyt, hΓ1y y hyp]
        exact hi₀.hF y hy
      have hcd := cΓ_dropsTo (rs := fs) hd' hF'
      have hΓ'0
          : ∀ y, y ≠ p → cΓ F₀ fs (Γ₁.bind decl.fvarId decl.type .token) y = cΓ F₀ fs Γ₀ y := by
        intro y hyp
        by_cases e' : y = decl.fvarId
        · subst e'; rw [cΓ_tok hΓ't rfl, cΓ_none hx hfx']
        · unfold cΓ; rw [hΓ'y y e', hΓ1y y hyp]
      have hΓt'' : ∀ y, cΓ F₀ fs (Γ''.set decl.fvarId none) y = cΓ F₀ fs Γ'' y := by
        intro y
        by_cases e' : y = decl.fvarId
        · subst e'
          obtain ⟨i₁, h1, h2⟩ := htok''t
          rw [cΓ_none (by simp [RcCtx.set]) hfx', cΓ_tok h1 (by rw [h2]; rfl)]
        · unfold cΓ; simp only [RcCtx.set, e', ↓ reduceIte]
      have hdrop0 : ∀ y, y ≠ p → DropPt (cΓ F₀ fs Γ₀ y) (ji.ctx y) := by
        intro y hyp
        have h1 : DropPt (cΓ F₀ fs (Γ₁.bind decl.fvarId decl.type .token) y) (cΓ F₀ fs Γ'' y) :=
          dropsTo_iff.1 hcd y
        rw [hΓ'0 y hyp] at h1
        show DropPt _ (cΓ F₀ fs (Γ''.set decl.fvarId none) y)
        rw [hΓt'']
        exact h1
      have hpnf : ∀ y iy, E y = some iy → ¬ F₀ y := fun y iy hy ⟨t', r, _, hr, hf⟩ =>
        hE₀.nf y iy hy t' r hr hf
      have hjwf : ji.ctx.WF := cΓ_wf hwft
      have hpd : ∀ y iy, E y = some iy → DropPt (some (incI iy)) (ji.ctx y) := by
        intro y iy hy
        have hyp : y ≠ p := fun e' => by rw [e', hE₀.hp] at hy; cases hy
        have hyt : y ≠ decl.fvarId := fun e' => by rw [e', hfx.2.2.2.2] at hy; cases hy
        rcases hE₀.st y iy hy with ⟨k', bb, hk', hm', hc', hb', h0⟩ | ⟨hm', hc', h0 | h0⟩
        · have h1 := hdrop0 y hyp
          rw [cΓ_some h0 rfl] at h1
          have h2 : fgt fs y ⟨.obj k' false bb, iy.ty, none⟩ = ⟨.obj k' false bb, iy.ty, none⟩ := by
            unfold fgt; split <;> rfl
          rw [h2] at h1
          have h3 : incI iy = ⟨.obj k' false (some [p]), iy.ty, none⟩ := by
            rcases iy with ⟨im, ity, ic⟩; simp only at hm' hc' ⊢; subst hm' hc'; simp [incI]; omega
          rw [h3]
          exact dropPt_rebase h1 hb' hk'
        · have h1 : ji.ctx y = none := by
            show cΓ F₀ fs (Γ''.set decl.fvarId none) y = none
            rw [hΓt'']
            exact cΓ_none (hnone'' y hyt h0) (hpnf y iy hy)
          rw [h1]
          simp [DropPt, incI, hm']
        · have h1 := hdrop0 y hyp
          rw [cΓ_some h0 (by rw [hm']; rfl)] at h1
          have h2 : fgt fs y iy = iy := by
            unfold fgt
            split
            · rcases iy with ⟨im, ity, ic⟩; simp only at hc' ⊢; rw [hc']
            · rfl
          have h3 : incI iy = iy := by simp [incI, hm']
          rw [h2] at h1
          rw [h3]
          exact h1
      -- the mask
      obtain ⟨hsz, hmk, hndz⟩ := hmask
      have hzi : ∀ i i' z, (i, z) ∈ zs → (i', z) ∈ zs → i = i' := fun i i' z h1 h2 => by
        obtain ⟨_, e1⟩ := hzL i z h1; obtain ⟨_, e2⟩ := hzL i' z h2; rw [e1] at e2; cases e2; rfl
      have hmaskE : ∀ z, some z ∈ mask.toList ↔ (E z).isSome := by
        intro z
        rw [hdomE]
        constructor
        · intro hm'
          obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hm'
          rw [Array.getElem?_toList] at hi'
          exact List.mem_map.2 ⟨(i, z), (hmk i z).1 hi', rfl⟩
        · intro hm'
          obtain ⟨⟨i, z'⟩, h1, rfl⟩ := List.mem_map.1 hm'
          exact List.mem_iff_getElem?.2 ⟨i, by rw [Array.getElem?_toList]; exact (hmk i _).2 h1⟩
      have hnodupM : (mask.toList.filterMap id).Nodup :=
        nodup_somes _ fun i j z h1 h2 => by
          rw [Array.getElem?_toList] at h1 h2
          exact hzi i j z ((hmk i z).1 h1) ((hmk j z).1 h2)
      have hfb
          : ∀ y q j,
            ji.flds y = some (q, j) → q ≠ decl.fvarId → (cX L ρ TT Γ₀).flds y = some (q, j) :=
        facts_back
          (fun y e' h' => hdom'' y e' h')
          (fun y e' h' => ((htok'' y).1 h').resolve_left e')
          hρback
          (fun q t' h' => (hi₀.ri q t' h').1)
          (fun j q h' hL => by rw [hi₀.lets.1, hv] at hL; cases hL)
      have hfc' : ∀ y q j, ji.flds y = some (q, j) → y ≠ c := by
        rintro y q j h1 rfl; obtain ⟨h2, -⟩ := factsOf_cases h1; rw [hc''] at h2; cases h2
      -- the cold path
      have slow_gen
          : ∀ (Γx : RcCtx) (bx : Option (List FVarId)) (cp : Option CtorInfo),
            Γx c = none → Γx p = some ⟨.obj (m + 1) e bx, ip.ty, cp⟩
              → DropPt ((Mode.obj? m bx).map fun md => (⟨md, ip.ty, cp⟩ : VarInfo)) (ji.ctx p)
              → (∀ y iy, E y = some iy → Γx y = some iy)
              → (∀ y, y ≠ p → E y = none → DropPt (Γx y) (ji.ctx y))
              → RcTypedTok S rt J'' (Γx.bind c uint8 .nonref)
                (((cX L ρ TT Γ₀).bindLet c (.isShared p)).setBool c (some true))
                (resetSlowF p mask rj c) := by
        intro Γx bx cp hxc hxp hdp hxE hxo
        have hsE : ∀ y iy, E y = some iy → (Γx.bind c uint8 .nonref) y = some iy := by
          intro y iy hy
          have hyc : y ≠ c := fun e' => by rw [e', hfc.2.2.2.2] at hy; cases hy
          simp [RcCtx.bind, RcCtx.set, hyc, hxE y iy hy]
        have hsp : (Γx.bind c uint8 .nonref) p = some ⟨.obj (m + 1) e bx, ip.ty, cp⟩ := by
          simp [RcCtx.bind, RcCtx.set, Ne.symm hcp, hxp]
        have hall
            : ∀ y,
              incAll mask.toList (Γx.bind c uint8 .nonref) y
                = if (E y).isSome then
                    ((Γx.bind c uint8 .nonref) y).map incI
                  else
                    (Γx.bind c uint8 .nonref) y := by
          intro y; rw [incAll_pt hnodupM]; simp only [hmaskE]
        have hallp
            : incAll mask.toList (Γx.bind c uint8 .nonref) p
              = some ⟨.obj (m + 1) e bx, ip.ty, cp⟩ := by
          rw [hall, hE₀.hp]; exact hsp
        refine reset_slow (Γ₂ := ji.ctx.bind c uint8 .nonref)
          (Γ₁ :=
            (incAll mask.toList (Γx.bind c uint8 .nonref)).set p
              ((Mode.obj? m bx).map fun md => ⟨md, ip.ty, cp⟩))
          hJ'' rfl rfl
          (fun z hz => ?_)
          hallp ⟨_, _, _, rfl⟩ (by unfold VarInfo.IsObj; simp [hpr])
          (by simp [RcCtx.consumeN, hallp]) ?_ ?_ (by simp [RcCtx.bind, RcCtx.set])
          (by simp [TokCtx.setBool]) ?_ ?_
        · obtain ⟨iz, hiz⟩ := Option.isSome_iff_exists.1 ((hmaskE z).1 hz)
          exact ⟨iz, hsE z iz hiz, (hE₀.ok z iz hiz).incable⟩
        · refine dropsTo_iff.2 fun y => ?_
          by_cases eyp : y = p
          · subst eyp
            simp only [RcCtx.set, ↓ reduceIte, RcCtx.bind, Ne.symm hcp]
            exact hdp
          · have e1
                : ((incAll mask.toList (Γx.bind c uint8 .nonref)).set p
                      ((Mode.obj? m bx).map fun md => (⟨md, ip.ty, cp⟩ : VarInfo)))
                    y
                  = incAll mask.toList (Γx.bind c uint8 .nonref) y := by
              simp [RcCtx.set, eyp]
            rw [e1, hall]
            by_cases eyc : y = c
            · subst eyc
              have h2 : (Γx.bind y uint8 .nonref) y = (ji.ctx.bind y uint8 .nonref) y := by
                simp [RcCtx.bind, RcCtx.set]
              rw [hfc.2.2.2.2, h2]
              exact dropPt_refl _
            · have h2 : (ji.ctx.bind c uint8 .nonref) y = ji.ctx y := by
                simp [RcCtx.bind, RcCtx.set, eyc]
              have h3 : (Γx.bind c uint8 .nonref) y = Γx y := by simp [RcCtx.bind, RcCtx.set, eyc]
              rw [h2, h3]
              cases hEy : E y with
              | some iy =>
                simp only [Option.isSome_some, ↓ reduceIte, hxE y iy hEy, Option.map_some]
                exact hpd y iy hEy
              | none =>
                simp only [Option.isSome_none, Bool.false_eq_true, ↓ reduceIte]; exact hxo y eyp hEy
        · exact wf_bind_fresh hjwf (cΓ_none (by simp [RcCtx.set, hct, hc'']) hfc.2.2.2.1)
            fun _ _ _ h => nomatch h
        · refine ⟨
            fun t' ti h1 => ⟨
              ti,
              by simpa [TokCtx.setBool, TokCtx.bindLet, TokCtx.setFld] using h1,
              rfl,
              rfl,
              fun _ h => h
            ⟩,
            fun y q j h1 hq => ?_
          ⟩
          have hqt : q ≠ decl.fvarId := fun e' => hq (by simp [ji, e'])
          simp only [TokCtx.setBool, TokCtx.bindLet, TokCtx.setFld, hfc' y q j h1, ↓ reduceIte]
          exact hfb y q j h1 hqt
        · refine dropsTo_iff.2 fun y => ?_
          by_cases eyc : y = c
          · subst eyc
            have h1 : ji.ctx y = none := cΓ_none (by simp [RcCtx.set, hct, hc'']) hfc.2.2.2.1
            have h2 : (ji.ctx.bind y uint8 .nonref) y = some ⟨.nonref, uint8, none⟩ := by
              simp [RcCtx.bind, RcCtx.set]
            rw [h2, h1]
            simp [DropPt]
          · simp only [RcCtx.bind, RcCtx.set, eyc, ↓ reduceIte]; exact dropPt_refl _
      have hfgtp : fgt fs p ip = ⟨.obj (m + 1) e b, ip.ty, (fgt fs p ip).ctor?⟩ := by
        rcases ip with ⟨im, ity, ic⟩; simp only at hm; subst hm; unfold fgt; split <;> rfl
      have hig : ¬ IsIgnoredTy ip.ty := not_ignored_of_possibleRef hpr
      have hcw0 : pin E (cΓ F₀ fs Γ₀) c = none := by
        rw [pin_of_none hfc.2.2.2.2]; exact cΓ_none hfc.1 hfc.2.2.2.1
      have hpw0 : pin E (cΓ F₀ fs Γ₀) p = some ⟨.obj (m + 1) e b, ip.ty, (fgt fs p ip).ctor?⟩ := by
        rw [pin_of_none hE₀.hp, cΓ_some hpi (by rw [hm]; rfl), hfgtp]
      have hufr
          : ∀ idx < mask.size,
            mask[idx]! = none
              → (Γ₀ (us idx).1 = none ∧ ¬ F₀ (us idx).1 ∧ E (us idx).1 = none) ∧ (us idx).1 ≠ c
                ∧ (us idx).1 ≠ p ∧ (us idx).1 ≠ decl.fvarId := by
        intro idx hidx hn
        have hmem : (us idx).1 ∈ Code.binders (resetFastF p mask rj c us) := by
          rw [resetFastF_eq]; exact mem_binders_fast _ idx hidx hn
        have hmM
            : (us idx).1 ∈ Code.binders (Code.let ⟨c, cbn, uint8, .isShared p⟩
              (mkIfF c uint8 rt' (resetSlowF p mask rj c) (resetFastF p mask rj c us))) := by
          rw [hBM]; exact List.mem_cons_of_mem _ hmem
        obtain ⟨h1, -, -, h4, h5⟩ := hfr _ (.inr (.inr (.inr (.inr hmM))))
        have hndM' := hndM
        rw [hBM, List.nodup_cons] at hndM'
        exact ⟨
          ⟨h1, h4, h5⟩,
          fun e' => hndM'.1 (e' ▸ hmem),
          fun e' => (by rw [e', hpi] at h1; cases h1),
          fun e' => htM (e' ▸ hmM)
        ⟩
      by_cases hA : Γ'' p = none
      · -- the object leaves the scope: the hot path reuses it
        have hm0 : m = 0 := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · exact h0
          · exfalso
            have h1 := dropsTo_iff.1 hd' p
            rw [hA, hΓ'y p (Ne.symm hxp), hΓ1] at h1
            simp [RcCtx.set, Mode.obj?, DropPt, Nat.pos_iff_ne_zero.1 h0] at h1
        subst hm0
        have hG' : G = List.range n := by simp [hG, hA]
        have hjp : ji.ctx p = none := by
          show cΓ F₀ fs (Γ''.set decl.fvarId none) p = none
          exact cΓ_none (by simp [RcCtx.set, Ne.symm hxp, hA]) hpF
        -- weaken to the context of the join point
        let Γ₀w := (Γ''.set decl.fvarId none).bind p ip.ty (.obj 1 e none) ip.ctor?
        have hΓ₀wp : Γ₀w p = some ⟨.obj 1 e none, ip.ty, ip.ctor?⟩ := by simp [Γ₀w, RcCtx.bind, hpr]
        have hΓ₀wy : ∀ y, y ≠ p → Γ₀w y = (Γ''.set decl.fvarId none) y := fun y e' => by
          simp [Γ₀w, RcCtx.bind, RcCtx.set, e']
        have hwk : Γ₀.DropsTo Γ₀w := by
          refine dropsTo_iff.2 fun y => ?_
          by_cases eyp : y = p
          · subst eyp
            rw [hpi, hΓ₀wp]
            rcases ip with ⟨im, ity, ic⟩
            simp only at hm ⊢
            subst hm
            simp [DropPt]
          · rw [hΓ₀wy y eyp]
            by_cases eyt : y = decl.fvarId
            · subst eyt; rw [hx]; simp [RcCtx.set, DropPt]
            · have h1 := dropsTo_iff.1 hd' y
              rw [hΓ'y y eyt, hΓ1y y eyp] at h1
              simpa [RcCtx.set, eyt] using h1
        have hwfw : Γ₀w.WF :=
          wf_bind_fresh hwft (by simp [RcCtx.set, Ne.symm hxp, hA]) fun _ _ _ h => by cases h
        let Γw := pin E (cΓ F₀ fs Γ₀w)
        have hwfW : Γw.WF :=
          pin_cΓ_wf hwfw hE₀.hp hE₀.ok (hE₀.drop hwk).ty ⟨
            _,
            hΓ₀wp,
            by simp [VarInfo.IsLive],
            isObjTy_of_possibleRef hpr,
            not_ignored_of_possibleRef hpr
          ⟩
        refine .weaken (pin_dropsTo (cΓ_dropsTo hwk hi₀.hF)) hwfW (TokCtx.DropsTo.refl _) ?_
        have hwp : Γw p = some ⟨.obj 1 e none, ip.ty, (fgt fs p ip).ctor?⟩ := by
          simp only [Γw]
          rw [pin_of_none hE₀.hp, cΓ_some hΓ₀wp rfl]
          by_cases hp' : p ∈ fs <;> simp [fgt, hp', hm]
        have hwc : Γw c = none := by
          simp only [Γw]
          rw [pin_of_none hfc.2.2.2.2]
          exact cΓ_none (by rw [hΓ₀wy c hcp]; simp [RcCtx.set, hct, hc'']) hfc.2.2.2.1
        have hwo : ∀ y, y ≠ p → E y = none → Γw y = ji.ctx y := by
          intro y hyp hEy
          simp only [Γw]
          rw [pin_of_none hEy]
          show cΓ F₀ fs Γ₀w y = cΓ F₀ fs (Γ''.set decl.fvarId none) y
          unfold cΓ
          rw [hΓ₀wy y hyp]
        -- the projections handed over to the token
        let ts : List (FVarId × Nat) :=
          (zs.filter fun iz => isObjE (E iz.2)).map fun iz => (iz.2, iz.1)
        have hts : ∀ z j, (z, j) ∈ ts ↔ (j, z) ∈ zs ∧ isObjE (E z) = true := by
          intro z j
          constructor
          · intro h
            obtain ⟨⟨j', z'⟩, h1, h2⟩ := List.mem_map.1 h
            simp only [Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact List.mem_filter.1 h1
          · intro h
            exact List.mem_map.2 ⟨(j, z), List.mem_filter.2 h, rfl⟩
        have hzsnd : (zs.map (·.2)).Nodup := by
          rw [List.Nodup, List.pairwise_map]
          refine (List.Pairwise.of_map
            (R := fun a b => a ≠ b)
            Prod.fst
            (fun a b h e => h (congrArg Prod.fst e))
            hndz).imp_of_mem fun {x y} hx hy hne heq => hne ?_
          obtain ⟨i, z⟩ := x
          obtain ⟨i', z'⟩ := y
          simp only at heq
          subst heq
          rw [hzi i i' z hx hy]
        have hobj
            : ∀ z,
              isObjE (E z) = true
                → ∃ iz k',
                  E z = some iz ∧ 1 ≤ k' ∧ iz.mode = .obj (k' - 1) false (some [p])
                    ∧ iz.ctor? = none
                    ∧ ∃ bb,
                      (bb = some [p] ∨ bb = none)
                        ∧ Γ₀ z = some ⟨.obj k' false bb, iz.ty, none⟩ := by
          intro z hz
          cases hEz : E z with
          | none => rw [hEz] at hz; cases hz
          | some iz =>
            rcases hE₀.st z iz hEz with ⟨k', bb, hk', hm', hc', hb', h0⟩ | ⟨hm', -, -⟩
            · exact ⟨iz, k', rfl, hk', hm', hc', bb, hb', h0⟩
            · rw [hEz] at hz; rcases iz with ⟨im, ity, ic⟩; simp only at hm'; subst hm'; cases hz
        have hnobj : ∀ z iz, E z = some iz → isObjE (E z) = false → iz.mode = .nonref := by
          intro z iz hz hno
          rcases hE₀.st z iz hz with ⟨k', bb, hk', hm', -, -, -⟩ | ⟨hm', -, -⟩
          · rw [hz] at hno; rcases iz with ⟨im, ity, ic⟩; simp only at hm'; subst hm'; cases hno
          · exact hm'
        have hzsome : ∀ z, (E z).isSome → ∃ j, (j, z) ∈ zs := fun z hz => by
          obtain ⟨⟨j, z'⟩, h1, h2⟩ := List.mem_map.1 ((hdomE z).1 hz)
          simp only at h2
          subst h2
          exact ⟨j, h1⟩
        have hbackp
            : ∀ z iz m' e' ps,
              Γw z = some iz → iz.mode = .obj m' e' (some ps) → p ∈ ps → z ∈ ts.map (·.1) := by
          intro z iz m' e' ps hz hmz hpz
          cases hEz : E z with
          | some iz' =>
            rw [show Γw z = some iz' from pin_of_some hEz] at hz
            cases hz
            cases hob : isObjE (E z)
            · rw [hnobj z iz hEz hob] at hmz; cases hmz
            · obtain ⟨j, hj⟩ := hzsome z (by simp [hEz])
              exact List.mem_map.2 ⟨(z, j), (hts z j).2 ⟨hj, hob⟩, rfl⟩
          | none =>
            exfalso
            by_cases ezp : z = p
            · subst ezp; rw [hwp] at hz; cases hz; simp at hmz
            · rw [hwo z ezp hEz] at hz
              obtain ⟨j, hj, -, -⟩ := hjwf z iz m' e' ps hz hmz p hpz
              rw [hjp] at hj
              cases hj
        have hcases
            : ∀ z j,
              (z, j) ∈ ts
                → z ≠ p ∧ (cX L ρ TT Γ₀).flds z = some (p, j)
                  ∧ ∃ m' e' ty' c', Γw z = some ⟨.obj m' e' (some [p]), ty', c'⟩ := by
          intro z j hzj
          obtain ⟨hj, hob⟩ := (hts z j).1 hzj
          obtain ⟨iz, k', hEz, hk', hm', hc', bb, hb', h0⟩ := hobj z hob
          refine ⟨
            fun e' => (by rw [e', hE₀.hp] at hEz; cases hEz),
            ?_,
            ⟨k' - 1, false, iz.ty, iz.ctor?, ?_⟩
          ⟩
          · obtain ⟨h', hL⟩ := hzL j z hj
            exact factsOf_par (by simp [h0]) hL (by simp [hpi])
          · rw [show Γw z = some iz from pin_of_some hEz]
            rcases iz with ⟨im, ity, ic⟩
            simp only at hm' ⊢
            rw [hm']
        refine .isSharedCases ts rfl rfl hwc hXc rfl hwp rfl (by omega) hig hpr ?_ ?_ ?_
          (fun k' hm' => (mkIfF_default hm').elim)
        · intro _ _
          refine ⟨?_, ?_, hcases, hbackp⟩
          · have : ts.map (·.1) = (zs.filter fun iz => isObjE (E iz.2)).map (·.2) := by
              simp [ts, List.map_map]
            rw [this]
            exact (List.filter_sublist.map _).nodup hzsnd
          · have : ts.map (·.2) = (zs.filter fun iz => isObjE (E iz.2)).map (·.1) := by
              simp [ts, List.map_map]
            rw [this]
            exact (List.filter_sublist.map _).nodup hndz
        · -- the hot path
          intro info k' h' hm' hc0 _ _
          obtain ⟨-, rfl⟩ := (mkIfF_ctor hm').resolve_right fun ⟨h1, _⟩ => by omega
          rw [resetFastF_eq]
          have hu'
              : ∀ idx < mask.size,
                mask[idx]! = none
                  → ((RcCtx.transfer Γw p ts).bind c uint8 .nonref) (us idx).1 = none
                    ∧ (us idx).1 ≠ c ∧ (us idx).1 ≠ p
                    ∧ ∀ y q j, ji.flds y = some (q, j) → y ≠ (us idx).1 := by
            intro idx hidx hn
            obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hufr idx hidx hn
            have hu'' : Γ'' (us idx).1 = none := hnone'' _ h6 h1
            have hwu : Γw (us idx).1 = none := by
              simp only [Γw]
              rw [pin_of_none h3]
              exact cΓ_none (by rw [hΓ₀wy _ h5]; simp [RcCtx.set, h6, hu'']) h2
            refine ⟨?_, h4, h5, fun y q j h7 e' => ?_⟩
            · have : RcCtx.transfer Γw p ts (us idx).1 = none := by
                unfold RcCtx.transfer; simp only [h5, ↓ reduceIte, hwu]
              simp [RcCtx.bind, RcCtx.set, h4, this]
            · obtain ⟨h8, -⟩ := factsOf_cases h7; rw [e', hu''] at h8; cases h8
          have hwfT : (RcCtx.transfer Γw p ts).WF := transfer_wf hwfW hbackp
          have htc : RcCtx.transfer Γw p ts c = none := by
            unfold RcCtx.transfer; simp only [hcp, ↓ reduceIte, hwc]
          refine reset_fast (ty := ip.ty) hJ'' rfl rfl (by simp [RcCtx.bind, RcCtx.set])
            (fun j hj => by rw [hG']; exact List.mem_range.2 (hsz ▸ hj))
            hu' (wf_bind_fresh hwfT htc fun _ _ _ h => nomatch h) ?_ mask.size (Nat.le_refl _) _
            (ts.map (·.2)) (by simp [TokCtx.setBool, TokCtx.setTok]) ?_ ?_
            (by simp [TokCtx.setBool]) ?_ ?_ ?_
          · refine dropsTo_iff.2 fun y => ?_
            by_cases eyc : y = c
            · subst eyc
              have h1 : ji.ctx y = none := cΓ_none (by simp [RcCtx.set, hct, hc'']) hfc.2.2.2.1
              have h2
                  : ((RcCtx.transfer Γw p ts).bind y uint8 .nonref) y
                    = some ⟨.nonref, uint8, none⟩ := by
                simp [RcCtx.bind, RcCtx.set]
              rw [h2, h1]
              simp [DropPt]
            · have h0
                  : ((RcCtx.transfer Γw p ts).bind c uint8 .nonref) y
                    = RcCtx.transfer Γw p ts y := by
                simp [RcCtx.bind, RcCtx.set, eyc]
              rw [h0]
              by_cases eyp : y = p
              · subst eyp; rw [hjp, transfer_self]; exact dropPt_refl _
              · cases hEy : E y with
                | none =>
                  have hny : y ∉ ts.map (·.1) := fun hm' => by
                    obtain ⟨⟨z, j⟩, hzj, rfl⟩ := List.mem_map.1 hm'
                    have := ((hts z j).1 hzj).2
                    rw [hEy] at this
                    cases this
                  rw [transfer_not eyp hny, hwo y eyp hEy]
                  exact dropPt_refl _
                | some iy =>
                  cases hob : isObjE (E y)
                  · have hny : y ∉ ts.map (·.1) := fun hm' => by
                      obtain ⟨⟨z, j⟩, hzj, rfl⟩ := List.mem_map.1 hm'
                      have := ((hts z j).1 hzj).2
                      rw [hob] at this
                      cases this
                    rw [transfer_not eyp hny, show Γw y = some iy from pin_of_some hEy]
                    have h3 := hpd y iy hEy
                    rwa [show incI iy = iy by simp [incI, hnobj y iy hEy hob]] at h3
                  · obtain ⟨iz, k', hEz, hk', hm', hc', bb, hb', h0'⟩ := hobj y hob
                    rw [hEy, Option.some.injEq] at hEz
                    subst hEz
                    obtain ⟨j, hj⟩ := hzsome y (by simp [hEy])
                    have hmy : y ∈ ts.map (·.1) :=
                      List.mem_map.2 ⟨(y, j), (hts y j).2 ⟨hj, hob⟩, rfl⟩
                    have hwy : Γw y = some ⟨.obj (k' - 1) false (some [p]), iy.ty, none⟩ := by
                      rw [show Γw y = some iy from pin_of_some hEy]
                      rcases iy with ⟨im, ity, ic⟩
                      simp only at hm' hc' ⊢
                      rw [hm', hc']
                    rw [transfer_mem eyp hmy hwy, show k' - 1 + 1 = k' by omega]
                    have h1 := hdrop0 y eyp
                    rw [cΓ_some h0' rfl,
                        show fgt fs y ⟨.obj k' false bb, iy.ty, none⟩
                            = ⟨.obj k' false bb, iy.ty, none⟩ by
                          unfold fgt; split <;> rfl]
                      at h1
                    exact dropPt_unback h1 hb' fun i' hi' n' e'' ps hmi hps' => by
                      obtain ⟨j', hj', -, -⟩ := hjwf y i' n' e'' ps hi' hmi p hps'
                      rw [hjp] at hj'
                      cases hj'
          · intro j hj
            obtain ⟨⟨z, j'⟩, hzj, rfl⟩ := List.mem_map.1 hj
            exact mask_lt ((hmk j' z).2 ((hts z j').1 hzj).1)
          · intro j hj hn hm'
            obtain ⟨⟨z, j'⟩, hzj, rfl⟩ := List.mem_map.1 hm'
            have := (hmk j' z).2 ((hts z j').1 hzj).1
            simp [getElem!_def, this] at hn
          · refine ⟨fun t' ti h1 => ?_, fun y q j h1 hq => ?_⟩
            · have h1' : (cX L ρ TT Γ₀).toks t' = some ti := h1
              have htp : t' ≠ p := by rintro rfl; rw [hXp] at h1'; cases h1'
              exact ⟨
                ti,
                by
                  simpa [TokCtx.setTok, TokCtx.setBool, TokCtx.bindLet, TokCtx.setFld, htp] using
                    h1',
                rfl,
                rfl,
                fun _ h => h
              ⟩
            · have hqt : q ≠ decl.fvarId := fun e' => hq (by simp [ji, e'])
              simp only [TokCtx.setTok, TokCtx.setBool, TokCtx.bindLet, TokCtx.setFld,
                hfc' y q j h1, ↓ reduceIte]
              exact hfb y q j h1 hqt
          · intro y k h1
            simp only [TokCtx.setTok, TokCtx.setBool, TokCtx.bindLet, TokCtx.setFld, hfc' y _ _ h1,
              ↓ reduceIte]
            obtain ⟨hy, q₀, h', hL, hc⟩ := factsOf_cases h1
            have hyt : y ≠ decl.fvarId := by rintro rfl; rw [hi₀.lets.1, hv] at hL; cases hL
            have hy₀ := hdom'' y hyt hy
            rcases hc with ⟨rfl, -⟩ | ⟨hρq, -⟩
            · obtain ⟨iy, hiy⟩ := Option.isSome_iff_exists.1 hy₀
              exact absurd htb (hi₀.pe y iy k _ h' hiy hL)
            · rcases hρ'case q₀ _ hρq with ⟨rfl, -, -⟩ | hρq'
              · exact factsOf_par hy₀ hL (by simp [hpi])
              · exact absurd htb (hi₀.rng q₀ _ hρq')
          · intro idx hidx hn
            obtain ⟨⟨h1, -, -⟩, -, h5, -⟩ := hufr idx hidx hn
            have : (cX L ρ TT Γ₀).toks (us idx).1 = none :=
              cX_toks_none fun ⟨_, h2, _⟩ => by rw [h1] at h2; cases h2
            simpa [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet, TokCtx.setFld, h5] using this
        · -- the cold path
          intro info k' h' hm' hne
          rcases mkIfF_ctor hm' with ⟨h1, -⟩ | ⟨-, rfl⟩
          · exact absurd h1 hne
          refine slow_gen Γw none _ hwc hwp ?_
            (fun y iy hy => pin_of_some hy)
            (fun y hyp hEy => by rw [hwo y hyp hEy]; exact dropPt_refl _)
          rw [hjp]
          simp [Mode.obj?, DropPt]
      · -- the object stays in scope: the hot path is dead
        have hB0 : ¬(m = 0 ∧ b = none) := fun ⟨h1, h2⟩ =>
          hA (hd'.weak.dom (by rw [hΓ'y p (Ne.symm hxp), hΓ1]; simp [RcCtx.set, Mode.obj?, h1, h2]))
        have hcdp
            : cΓ F₀ fs (Γ₁.bind decl.fvarId decl.type .token) p
              = (Mode.obj? m b).map fun md => (⟨md, ip.ty, (fgt fs p ip).ctor?⟩ : VarInfo) := by
          unfold cΓ
          rw [hΓ'y p (Ne.symm hxp), hΓ1]
          simp only [RcCtx.set, ↓ reduceIte]
          cases hob : Mode.obj? m b with
          | none => simp [hpF]
          | some md =>
            have : md.isTok = false := by
              unfold Mode.obj? at hob
              split at hob
              · cases hob
              · cases hob; rfl
            simp only [Option.map_some, this, Bool.false_eq_true, ↓ reduceIte]
            obtain ⟨n', e', b', rfl⟩ : ∃ n' e' b', md = .obj n' e' b' := by
              unfold Mode.obj? at hob; split at hob <;> cases hob; exact ⟨_, _, _, rfl⟩
            by_cases hp' : p ∈ fs <;> simp [fgt, hp', hm]
        refine .isSharedCases [] rfl rfl hcw0 hXc rfl hpw0 rfl (by omega) hig hpr
          (fun h1 h2 => absurd ⟨by omega, h2⟩ hB0)
          (fun _ _ _ _ _ h1 h2 => absurd ⟨by omega, h2⟩ hB0)
          ?_
          (fun k' hm' => (mkIfF_default hm').elim)
        intro info k' h' hm' hne
        rcases mkIfF_ctor hm' with ⟨h1, -⟩ | ⟨-, rfl⟩
        · exact absurd h1 hne
        refine slow_gen _ b _ hcw0 hpw0 ?_ (fun y iy hy => pin_of_some hy) (fun y hyp hEy => ?_)
        · have h1 : DropPt (cΓ F₀ fs (Γ₁.bind decl.fvarId decl.type .token) p) (cΓ F₀ fs Γ'' p) :=
            dropsTo_iff.1 hcd p
          rw [hcdp] at h1
          show DropPt _ (cΓ F₀ fs (Γ''.set decl.fvarId none) p)
          rw [hΓt'']
          exact h1
        · rw [pin_of_none hEy]; exact hdrop0 y hyp

end

end Lean.Compiler.LCNF.ERSpec
