module

public import Verif.VerifiedLcnfImpure.Semantics.Impure.Wp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Attr
import all Lean.Compiler.LCNF.Basic

/-!
Lemmas about the Impure-level semantics (`Semantics/Impure/Wp.lean`): `Impure.LetValue.wp` is monotone and
invariant under environments that agree on its free variables, writes preserve well-formed scalar
areas, and `Impure.Code.Wp` has weakening, inversion, frame, join point and `cases` lemmas, and
`Impure.Decl.wp` carries over to refined bodies.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Impure

theorem ScalarArea.WF.write
    {m : ScalarArea} {off : Nat} {sv : ScalarVal} (hm : m.WF) (hb : off + sv.1.bytes ≤ m.size)
    : (m.write off sv).WF := by
  have hw
      : ∀ o w,
        (m.write off sv).entries o = some w
          → (o = off ∧ w = sv)
            ∨ (o ≠ off ∧ m.entries o = some w ∧ (o + w.1.bytes ≤ off ∨ off + sv.1.bytes ≤ o)) := by
    intro o w h
    unfold ScalarArea.write at h
    by_cases ho : o = off
    · simp only [ho, ↓ reduceIte, Option.some.injEq] at h; exact .inl ⟨ho, h.symm⟩
    · grind
  refine ⟨fun o w h => ?_, fun o₁ o₂ w₁ w₂ h₁ h₂ hne => ?_⟩
  · rcases hw o w h with ⟨rfl, rfl⟩ | ⟨-, h, -⟩
    · exact hb
    · exact hm.1 o w h
  · rcases hw o₁ w₁ h₁ with ⟨rfl, rfl⟩ | ⟨hn₁, h₁, hd₁⟩
      <;> rcases hw o₂ w₂ h₂ with ⟨rfl, rfl⟩ | ⟨hn₂, h₂, hd₂⟩
    · exact absurd rfl hne
    · exact hd₂.symm
    · exact hd₁
    · exact hm.2 o₁ o₂ w₁ w₂ h₁ h₂ hne

theorem Impure.Call.mono
    {sigs : Sigs} {Δ₁ Δ₂ : Env} (hΔ : Δ₁.Le Δ₂)
    {K₁ K₂ : Impure.Post} (hK : ∀ t r, K₁ t r → K₂ t r)
    {f args t} (h : Impure.Call sigs Δ₁ f args t K₁)
    : Impure.Call sigs Δ₂ f args t K₂ := by
  obtain ⟨ha, P, hP, hPK⟩ := h
  exact ⟨ha, P, hΔ _ _ _ _ hP, fun t' r hr ht => hK _ r (hPK t' r hr ht)⟩

theorem Impure.Apply.mono
    {sig : Sigs} {Δ₁ Δ₂ : Env} (hΔ : Δ₁.Le Δ₂) {K₁ K₂ : Impure.Post} (hK : ∀ t r, K₁ t r → K₂ t r)
    : ∀ {fn args t}, Impure.Apply sig Δ₁ fn args t K₁ → Impure.Apply sig Δ₂ fn args t K₂ := by
  intro fn args t
  induction h : args.length using Nat.strongRecOn generalizing fn args t with
  | _ n ih =>
    subst h
    cases fn <;> simp only [Impure.Apply] <;> try exact id
    intro ⟨hs, h⟩
    refine ⟨hs, ?_⟩
    revert h
    split
    · exact id
    split
    · exact id
    split
    · exact hK _ _
    split
    · exact Impure.Call.mono hΔ hK
    · refine Impure.Call.mono hΔ (fun t' r hr => ih _ ?_ rfl hr)
      simp only [List.length_drop]
      omega

theorem Impure.LetValue.wp_mono
    {sig : Sigs} {Δ₁ Δ₂ : Env} {ρ : ValEnv} {type : Expr} {v : LetValue .impure} {t : Impure.Trace}
    (hΔ : Δ₁.Le Δ₂)
    {K₁ K₂ : Impure.Post} (hK : ∀ t r, K₁ t r → K₂ t r)
    : LetValue.wp sig Δ₁ ρ type v t K₁ → LetValue.wp sig Δ₂ ρ type v t K₂ := by
  cases v <;> simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure]
    <;> grind [Impure.Apply.mono, Impure.Call.mono]

theorem Impure.LetValue.wp_mono'
    {sig : Sigs} {Δ : Env} {ρ : ValEnv} {type : Expr} {v : LetValue .impure} {t : Impure.Trace}
    {K₁ K₂ : Impure.Post} (hK : ∀ t r, K₁ t r → K₂ t r)
    : LetValue.wp sig Δ ρ type v t K₁ → LetValue.wp sig Δ ρ type v t K₂ :=
  LetValue.wp_mono (.refl _) hK

theorem Impure.LetValue.wp_congr_env
    {sig : Sigs} {Δ type t K} {ρ₁ ρ₂ : ValEnv} {v : LetValue .impure}
    (h : ∀ x, LetValue.fv v x → ρ₁ x = ρ₂ x)
    : LetValue.wp sig Δ ρ₁ type v t K = LetValue.wp sig Δ ρ₂ type v t K := by
  have hargs
      : ∀ as : Array (Arg .impure),
        (∀ x, .fvar x ∈ as → LetValue.fv v x) → ρ₁.evalArgs as = ρ₂.evalArgs as := fun as has =>
    ValEnv.evalArgs_congr fun x hx => h x (has x hx)
  cases v <;> simp only [LetValue.fv] at h hargs <;> simp only [LetValue.wp]
  case fvar f as => rw [h f (.inl rfl), hargs as fun _ => .inr]
  case ctor => rw [hargs _ fun _ => id]
  case fap => rw [hargs _ fun _ => id]
  case pap => rw [hargs _ fun _ => id]
  case reuse y _ _ as _ => rw [h y (.inl rfl), hargs as fun _ => .inr]
  all_goals first | rfl | rw [h _ rfl]

/-- A let value that admits a postcondition reads only defined variables. -/
theorem Impure.LetValue.wp_isSome_of_fv
    {sig Δ ρ type t K} {v : LetValue .impure} {x : FVarId}
    (hx : LetValue.fv v x) (h : LetValue.wp sig Δ ρ type v t K)
    : (ρ x).isSome := by
  cases hn : ρ x with
  | some => rfl
  | none =>
    exfalso
    have he : ∀ as, Arg.fvar x ∈ as → ρ.evalArgs as = none := fun _ h =>
      ValEnv.evalArgs_eq_none h hn
    cases v <;> simp only [LetValue.fv] at hx
      <;> simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure] at h <;> grind

/-! Unfoldings of the let values that match on the value of their operand. -/

theorem Impure.LetValue.wp_reset {sig Δ ρ type t K n y h}
    : LetValue.wp sig Δ ρ type (.reset n y h) t K
      ↔ ∃ c,
        ρ y = some (.ctor c)
          ∧ (¬(c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0) ∧ n = c.objs.length)
          ∧ K t (.token c) := by
  simp only [LetValue.wp, Option.Holds_bind]
  grind

theorem Impure.LetValue.wp_reuse {sig Δ ρ type t K x info upd as h}
    : LetValue.wp sig Δ ρ type (.reuse x info upd as h) t K
      ↔ ∃ c vs r,
        ρ x = some (.token c) ∧ ρ.evalArgs as = some vs ∧ Val.mkCtor info vs = some r
          ∧ ((Val.ctor c).HasShape info ∧ (upd = false → c.tag = info.cidx)) ∧ K t r := by
  simp only [LetValue.wp, Option.Holds_bind]
  grind

theorem Impure.LetValue.wp_isShared {sig Δ ρ type t K y h}
    : LetValue.wp sig Δ ρ type (.isShared y h) t K
      ↔ ∃ c,
        ρ y = some (.ctor c) ∧ ¬(c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0)
          ∧ ∀ b, K t (.bool b) := by
  simp only [LetValue.wp, Option.Holds_bind]
  grind

theorem Impure.Val.hasTy_tobject (pv : Val) : pv.HasTy ImpureType.tobject := trivial

theorem Impure.Val.HasTys.length_eq
    : {ps : List (Param .impure)} → {vs : List Val} → Val.HasTys ps vs → vs.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [Val.HasTys.length_eq h]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem Impure.Val.HasTys.getElem
    : {ps : List (Param .impure)} → {vs : List Val} → Val.HasTys ps vs
      → ∀ (i : Nat) (h : i < ps.length) (h' : i < vs.length), vs[i].HasTy ps[i].type
  | _ :: _, _ :: _, ⟨hv, _⟩, 0, _, _ => hv
  | _ :: _, _ :: _, ⟨_, h⟩, i + 1, hi, hi' =>
    Val.HasTys.getElem h i (by simpa using hi) (by simpa using hi')
  | [], _, _, _, hi, _ => by simp at hi
  | _ :: _, [], _, _, _, hi' => by simp at hi'

theorem Impure.ValEnv.evalArgs_getElem?
    {ρ : ValEnv} {as : Array (Arg .impure)} {vs : List Val} (h : ρ.evalArgs as = some vs)
    {i : Nat} {a : Arg .impure} (hi : as[i]? = some a)
    : vs[i]? = ρ.evalArg a := by
  rcases as with ⟨as⟩
  simp only [ValEnv.evalArgs, List.getElem?_toArray] at h hi
  induction as generalizing vs i with
  | nil => simp at hi
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq]
      at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [hb]
    | succ i => simpa using ih hbs (by simpa using hi)

theorem Impure.Val.HasTys.getElem?
    {ps : List (Param .impure)} {vs : List Val} (h : Val.HasTys ps vs)
    {i : Nat} {v : Val} (hv : vs[i]? = some v)
    : ∃ (hi : i < ps.length), v.HasTy ps[i].type := by
  have hlen := h.length_eq
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hv
  exact ⟨hlen ▸ hi', h.getElem i (hlen ▸ hi') hi'⟩

/-- A function with a contract for calls without arguments has no parameters. -/
theorem TypedContracts.nullary
    {sigs : Sigs} {Δ : Env} (h : TypedContracts sigs Δ)
    {f : Name} {t : Impure.Trace} {P : Impure.Post} (hP : Δ f [] t P)
    : ∀ ps, sigs.params f = some ps → Val.HasTys ps.toList [] := by
  intro ps hps
  simp only [Sigs.params, Option.map_eq_some_iff] at hps
  obtain ⟨sig, hsig, rfl⟩ := hps
  exact h.args f [] t P hP sig hsig

/-- An `extern` declaration whose signature is saved satisfies its typed contracts. -/
theorem TypedContracts.extern_wp
    {sigs : Sigs} {Δ : Env} (h : TypedContracts sigs Δ)
    {decl : Decl .impure} {e : ExternAttrData}
    (hv : decl.value = .extern e) (hsig : sigs decl.name = some decl.toSignature)
    {args : List Val} {t : Impure.Trace} {Q : Impure.Post} (hQ : Δ decl.name args t Q)
    : Decl.wp sigs Δ decl args t Q := by
  have hargs := h.args _ _ _ _ hQ _ hsig
  refine ⟨hargs, ?_⟩
  rw [hv]
  refine ⟨fun _ hps => ?_, _, hQ, fun t' _ hq ht => ⟨t', rfl, ht _ (by simp [Sigs.ret, hsig]), hq⟩⟩
  simp only [Sigs.params, hsig, Option.map_some, Option.some.injEq] at hps
  exact hps ▸ hargs

/-! ## Calls without arguments -/

theorem Impure.Spec.nullary_silent
    {S : Impure.Spec} (h : S.nullary.Silent) {t : Impure.Trace} {P : Impure.Post} (hS : S [] t P)
    : S [] t (fun t' r => t' = [] ∧ P t' r) :=
  (h [] t P ⟨rfl, hS⟩).2

theorem Impure.Spec.nullary_historyAgnostic
    {S : Impure.Spec} (h : S.nullary.HistoryAgnostic)
    {t₁ t₂ : Impure.Trace} {P : Impure.Post} (hS : S [] t₁ P)
    : S [] t₂ P :=
  (h [] t₁ t₂ P ⟨rfl, hS⟩).2

/-! ## The judgment `Impure.Code.Wp` -/

mutual

/--
Weakening: weaker contracts, join points (on the join points that `c` jumps to), and postcondition,
and an environment that agrees on the free variables of `c`.
-/
theorem Impure.Code.Wp.weaken {sig Δ}
    : {J : JEnv} → {ρ : ValEnv} → {t : Impure.Trace} → {Q : Impure.Post} → {c : Code .impure}
      → Code.Wp sig Δ J ρ t Q c
      → ∀ {Δ' : Env} {J' : JEnv} {ρ' : ValEnv} {Q' : Impure.Post},
        Δ.Le Δ' → (∀ j t vs, Code.jfv c j → J j t vs → J' j t vs) → (∀ t r, Q t r → Q' t r)
          → (∀ x, Code.fv c x → ρ x = ρ' x)
          → Code.Wp sig Δ' J' ρ' t Q' c
  | _, _, _, _, _, .let K hK hty hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    refine .let K ?_ hty fun t' r hr =>
      (hk t' r hr).weaken hΔ hJ hQ (ValEnv.agree_set r fun x hx hk => hρ x (.inr ⟨hx, hk⟩))
    rw [← LetValue.wp_congr_env fun x hx => hρ x (.inl hx)]
    exact LetValue.wp_mono hΔ (fun _ _ => id) hK
  | _, _, _, _, _, .jp (j := j) Jj hJj hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .jp Jj
      (fun t' vs h =>
        (hJj t' vs h).weaken hΔ
          (fun i t'' ws hi => hJ i t'' ws (.inl hi))
          hQ
          (fun x hn hx => hρ x (.inl ⟨hn, hx⟩)))
      (hk.weaken hΔ
        (JEnv.set_imp j (fun _ _ => id) fun i t' ws hij hi => hJ i t' ws (.inr ⟨hij, hi⟩)) hQ
        (fun x hx => hρ x (.inr hx)))
  | _, _, _, _, _, .jmp has h, _, _, _, _, _, hJ, _, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .jmp ((ValEnv.evalArgs_congr hρ).symm.trans has) (hJ _ _ _ rfl h)
  | _, _, _, _, _, .cases hd hs hsh hsel hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    obtain ⟨a, ha, hak⟩ := selectAlt_mem hsel
    simp only [Code.jfv] at hJ
    refine .cases ((hρ _ ((Code.fv_cases _ _).2 (.inl rfl))).symm.trans hd) hs hsh hsel
      (hk.weaken hΔ (fun j t vs hj => hJ j t vs (Alts.jfv_of_mem ha (hak ▸ hj))) hQ fun x hx => ?_)
    exact hρ x ((Code.fv_cases _ x).2 (.inr ⟨a, by simp [Cases.alts, ha], hak ▸ hx⟩))
  | _, _, _, _, _, .ret hx h, _, _, _, _, _, _, hQ, hρ => by
    simp only [Code.fv] at hρ
    exact .ret ((hρ _ rfl).symm.trans hx) (hQ _ _ h)
  | _, _, _, _, _, .oset hx hy hs hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .oset ((hρ _ (.inl rfl)).symm.trans hx)
      ((ValEnv.evalArg_congr fun z hz => hρ z (.inr (.inl hz))).symm.trans hy) hs
      (hk.weaken hΔ hJ hQ (ValEnv.agree_set _ fun z _ hz => hρ z (.inr (.inr hz))))
  | _, _, _, _, _, .uset hx hy hs hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .uset ((hρ _ (.inl rfl)).symm.trans hx) ((hρ _ (.inr (.inl rfl))).symm.trans hy) hs
      (hk.weaken hΔ hJ hQ (ValEnv.agree_set _ fun z _ hz => hρ z (.inr (.inr hz))))
  | _, _, _, _, _, .sset hx hy ht hs hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .sset ((hρ _ (.inl rfl)).symm.trans hx) ((hρ _ (.inr (.inl rfl))).symm.trans hy) ht hs
      (hk.weaken hΔ hJ hQ (ValEnv.agree_set _ fun z _ hz => hρ z (.inr (.inr hz))))
  | _, _, _, _, _, .setTag hx hs hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .setTag ((hρ _ (.inl rfl)).symm.trans hx) hs
      (hk.weaken hΔ hJ hQ (ValEnv.agree_set _ fun z _ hz => hρ z (.inr hz)))
  | _, _, _, _, _, .inc hk, _, _, _, _, hΔ, hJ, hQ, hρ
  | _, _, _, _, _, .dec hk, _, _, _, _, hΔ, hJ, hQ, hρ
  | _, _, _, _, _, .del hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    first
    | exact .inc (hk.weaken hΔ hJ hQ (fun z hz => hρ z (.inr hz)))
    | exact .dec (hk.weaken hΔ hJ hQ (fun z hz => hρ z (.inr hz)))
    | exact .del (hk.weaken hΔ hJ hQ (fun z hz => hρ z (.inr hz)))

theorem Impure.Code.WpJp.weaken {sig Δ}
    : {J : JEnv} → {ρ : ValEnv} → {Q : Impure.Post} → {j : FVarId} → {ps : Array (Param .impure)}
      → {body : Code .impure} → {t : Impure.Trace} → {vs : List Val}
      → Code.WpJp sig Δ J ρ Q j ps body t vs
      → ∀ {Δ' : Env} {J' : JEnv} {ρ' : ValEnv} {Q' : Impure.Post},
        Δ.Le Δ' → (∀ i t ws, Code.jfv body i → J i t ws → J' i t ws) → (∀ t r, Q t r → Q' t r)
          → (∀ x, x ∉ ps.toList.map (·.fvarId) → Code.fv body x → ρ x = ρ' x)
          → Code.WpJp sig Δ' J' ρ' Q' j ps body t vs
  | _, _, _, j, _, _, _, _, .intro Jj hJj hlen hty hb, _, _, _, _, hΔ, hJ, hQ, hρ =>
    .intro Jj
      (fun t' ws h => (hJj t' ws h).weaken hΔ hJ hQ hρ)
      hlen hty
      (hb.weaken hΔ (JEnv.set_imp j (fun _ _ => id) fun i t' ws _ hi => hJ i t' ws hi) hQ
        (fun x hx => ValEnv.bindAll_agree (by simpa using hlen) fun hn => hρ x hn hx))

end

theorem Impure.Code.Wp.mono
    {sig Δ₁ Δ₂ J₁ J₂ ρ t Q₁ Q₂} {c : Code .impure}
    (hΔ : Δ₁.Le Δ₂) (hJ : J₁.Le J₂) (hQ : ∀ t r, Q₁ t r → Q₂ t r) (h : Code.Wp sig Δ₁ J₁ ρ t Q₁ c)
    : Code.Wp sig Δ₂ J₂ ρ t Q₂ c :=
  h.weaken hΔ (fun j t vs _ => hJ j t vs) hQ fun _ _ => rfl

/-- The arguments that enter a join point satisfy every invariant closed under its body. -/
theorem Impure.Code.WpJp.lfp
    {sig Δ J ρ Q j ps body} {L : Impure.Trace → List Val → Prop}
    (hL : ∀ t ws,
      ws.length = ps.size → Val.HasTys ps.toList ws
        → Code.Wp sig Δ (J.set j L) (ρ.bindAll ps.toList ws) t Q body
        → L t ws)
    : ∀ {t vs}, Code.WpJp sig Δ J ρ Q j ps body t vs → L t vs
  | _, _, .intro _ hJj hlen hty hb =>
    hL _ _ hlen hty
      (hb.weaken (.refl _)
        (JEnv.set_imp j (fun t ws h => Code.WpJp.lfp hL (hJj t ws h)) fun _ _ _ _ _ => id)
        (fun _ _ => id)
        fun _ _ => rfl)

/-! ## Unfolding by one rule -/

section Unfold

variable {sig : Sigs} {Δ : Env} {J : JEnv} {ρ : ValEnv} {t : Impure.Trace} {Q : Impure.Post}

@[impureWp_unfold]
theorem Impure.Code.Wp.let_iff {decl : LetDecl .impure} {k : Code .impure}
    : Code.Wp sig Δ J ρ t Q (.let decl k)
      ↔ LetValue.wp sig Δ ρ decl.type decl.value t fun t' r =>
        r.HasTy decl.type ∧ Code.Wp sig Δ J (ρ.set decl.fvarId r) t' Q k := by
  refine ⟨fun | .let _ hK hty hk => ?_, fun h => .let _ h (fun _ _ hr => hr.1) fun _ _ hr => hr.2⟩
  exact LetValue.wp_mono (.refl _) (fun t' r hr => ⟨hty t' r hr, hk t' r hr⟩) hK

/--
A join point declaration amounts to the jumps to it lying in every invariant closed under its body.
-/
@[impureWp_unfold]
theorem Impure.Code.Wp.jp_iff
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {ty : Expr} {body k : Code .impure}
    : Code.Wp sig Δ J ρ t Q (.jp ⟨j, n, ps, ty, body⟩ k)
      ↔ ∀ Jj : Impure.Trace → List Val → Prop,
        (∀ t' vs,
            vs.length = ps.size → Val.HasTys ps.toList vs
              → Code.Wp sig Δ (J.set j Jj) (ρ.bindAll ps.toList vs) t' Q body
              → Jj t' vs)
          → Code.Wp sig Δ (J.set j Jj) ρ t Q k := by
  refine ⟨
    fun h L hL => ?_,
    fun h => .jp _ (fun _ _ => id) (h _ fun _ _ hlen hty hb => .intro _ (fun _ _ => id) hlen hty hb)
  ⟩
  cases h with
  | jp Jj hJj hk =>
    exact hk.weaken (.refl _)
      (JEnv.set_imp j (fun t' vs h => (hJj t' vs h).lfp hL) fun _ _ _ _ _ => id)
      (fun _ _ => id)
      fun _ _ => rfl

theorem Impure.Code.Wp.jp_iff' {decl : FunDecl .impure} {k : Code .impure}
    : Code.Wp sig Δ J ρ t Q (.jp decl k)
      ↔ ∀ Jj : Impure.Trace → List Val → Prop,
        (∀ t' vs,
            vs.length = decl.params.size → Val.HasTys decl.params.toList vs
              → Code.Wp sig Δ (J.set decl.fvarId Jj) (ρ.bindAll decl.params.toList vs) t' Q
                decl.value
              → Jj t' vs)
          → Code.Wp sig Δ (J.set decl.fvarId Jj) ρ t Q k := by
  cases decl; exact Code.Wp.jp_iff

@[impureWp_unfold]
theorem Impure.Code.Wp.jmp_iff {j : FVarId} {as : Array (Arg .impure)}
    : Code.Wp sig Δ J ρ t Q (.jmp j as)
      ↔ match ρ.evalArgs as with
        | some vs => J j t vs
        | none => False := by
  refine ⟨fun | .jmp has h => by simp only [has]; exact h, fun h => ?_⟩
  split at h
  · exact .jmp ‹_› h
  · exact h.elim

@[impureWp_unfold]
theorem Impure.Code.Wp.cases_iff {tn : Name} {rt : Expr} {d : FVarId} {alts : List (Alt .impure)}
    : Code.Wp sig Δ J ρ t Q (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
      ↔ match ρ d with
        | some dv =>
          ∃ tag,
            dv.DiscrOk tn tag ∧ Alts.ShapeClaim dv tag alts
              ∧ ∃ k, selectAlt tag alts = some k ∧ Code.Wp sig Δ J ρ t Q k
        | none => False := by
  refine ⟨fun | .cases hd hs hsh hsel hk => ?_, fun h => ?_⟩
  · simp only [hd]; exact ⟨_, hs, hsh, _, hsel, hk⟩
  · split at h
    · obtain ⟨tag, hs, hsh, k, hsel, hk⟩ := h
      exact .cases ‹_› hs hsh hsel hk
    · exact h.elim

@[impureWp_unfold]
theorem Impure.Code.Wp.return_iff {x : FVarId}
    : Code.Wp sig Δ J ρ t Q (.return x)
      ↔ match ρ x with
        | some v => Q t v
        | none => False := by
  refine ⟨fun | .ret hx h => by simp only [hx]; exact h, fun h => ?_⟩
  split at h
  · exact .ret ‹_› h
  · exact h.elim

@[impureWp_unfold]
theorem Impure.Code.Wp.unreach_iff {ty : Expr} : Code.Wp sig Δ J ρ t Q (.unreach ty) ↔ False :=
  ⟨nofun, False.elim⟩

@[impureWp_unfold]
theorem Impure.Code.Wp.oset_iff {x : FVarId} {i : Nat} {y : Arg .impure} {k h}
    : Code.Wp sig Δ J ρ t Q (.oset x i y k h)
      ↔ match ρ x, ρ.evalArg y with
        | some xv, some yv =>
          match xv.setObj? i yv with
          | some xv' => Code.Wp sig Δ J (ρ.set x xv') t Q k
          | none => False
        | _, _ => False := by
  refine ⟨fun | .oset hx hy hs hk => by simp only [hx, hy, hs]; exact hk, fun h => ?_⟩
  (repeat' split at h) <;> first | exact h.elim | exact .oset ‹_› ‹_› ‹_› h

@[impureWp_unfold]
theorem Impure.Code.Wp.uset_iff {x : FVarId} {i : Nat} {y : FVarId} {k h}
    : Code.Wp sig Δ J ρ t Q (.uset x i y k h)
      ↔ match ρ x, ρ y with
        | some xv, some yv =>
          match xv.setUSize? i yv with
          | some xv' => Code.Wp sig Δ J (ρ.set x xv') t Q k
          | none => False
        | _, _ => False := by
  refine ⟨fun | .uset hx hy hs hk => by simp only [hx, hy, hs]; exact hk, fun h => ?_⟩
  (repeat' split at h) <;> first | exact h.elim | exact .uset ‹_› ‹_› ‹_› h

@[impureWp_unfold]
theorem Impure.Code.Wp.sset_iff {x : FVarId} {n off : Nat} {y : FVarId} {ty : Expr} {k h}
    : Code.Wp sig Δ J ρ t Q (.sset x n off y ty k h)
      ↔ match ρ x, ρ y, ScalarTy.ofExpr? ty with
        | some xv, some yv, some st =>
          match xv.setScalar? n off st yv with
          | some xv' => Code.Wp sig Δ J (ρ.set x xv') t Q k
          | none => False
        | _, _, _ => False := by
  refine ⟨fun | .sset hx hy ht hs hk => by simp only [hx, hy, ht, hs]; exact hk, fun h => ?_⟩
  (repeat' split at h) <;> first | exact h.elim | exact .sset ‹_› ‹_› ‹_› ‹_› h

@[impureWp_unfold]
theorem Impure.Code.Wp.setTag_iff {x : FVarId} {cidx : Nat} {k h}
    : Code.Wp sig Δ J ρ t Q (.setTag x cidx k h)
      ↔ match ρ x >>= (·.setTag? cidx) with
        | some xv' => Code.Wp sig Δ J (ρ.set x xv') t Q k
        | none => False := by
  refine ⟨fun | .setTag hx hs hk => ?_, fun h => ?_⟩
  · simp only [hx, Option.bind_eq_bind, Option.bind_some, hs]; exact hk
  split at h
  · next heq =>
      obtain ⟨xv, hx, hs⟩ := Option.bind_eq_some_iff.1 heq
      exact .setTag hx hs h
  · exact h.elim

@[impureWp_unfold]
theorem Impure.Code.Wp.inc_iff {x : FVarId} {n : Nat} {c p : Bool} {k h}
    : Code.Wp sig Δ J ρ t Q (.inc x n c p k h) ↔ Code.Wp sig Δ J ρ t Q k :=
  ⟨fun | .inc hk => hk, .inc⟩

@[impureWp_unfold]
theorem Impure.Code.Wp.dec_iff {x : FVarId} {n : Nat} {c p : Bool} {o : Option Nat} {k h}
    : Code.Wp sig Δ J ρ t Q (.dec x n c p o k h) ↔ Code.Wp sig Δ J ρ t Q k :=
  ⟨fun | .dec hk => hk, .dec⟩

@[impureWp_unfold]
theorem Impure.Code.Wp.del_iff {x : FVarId} {k h}
    : Code.Wp sig Δ J ρ t Q (.del x k h) ↔ Code.Wp sig Δ J ρ t Q k :=
  ⟨fun | .del hk => hk, .del⟩

@[impureWp_unfold]
theorem Impure.Code.Wp.fun_iff {decl : FunDecl .impure} {k h}
    : Code.Wp sig Δ J ρ t Q (.fun decl k h) ↔ False :=
  ⟨nofun, False.elim⟩

end Unfold

/-! ## Environment agreement -/

theorem Impure.Code.Wp.congr_env
    {sig Δ t Q} (c : Code .impure) {J : JEnv} {ρ₁ ρ₂ : ValEnv} (h : ∀ x, Code.fv c x → ρ₁ x = ρ₂ x)
    : Code.Wp sig Δ J ρ₁ t Q c ↔ Code.Wp sig Δ J ρ₂ t Q c := ⟨
  fun hw => hw.weaken (.refl _) (fun _ _ _ _ => id) (fun _ _ => id) h,
  fun hw => hw.weaken (.refl _) (fun _ _ _ _ => id) (fun _ _ => id) fun x hx => (h x hx).symm
⟩

/-- Updating a variable that `c` does not read is irrelevant. -/
theorem Impure.Code.Wp.set_of_not_fv
    {sig Δ J ρ t Q} {c : Code .impure} {x : FVarId} (h : ¬ Code.fv c x) (v : Val)
    : Code.Wp sig Δ J (ρ.set x v) t Q c ↔ Code.Wp sig Δ J ρ t Q c :=
  Code.Wp.congr_env c fun _ hy => ValEnv.set_ne _ _ fun he => h (he ▸ hy)

/-- Binding a join point that `c` does not jump to is irrelevant. -/
theorem Impure.Code.Wp.jset_of_not_jfv
    {sig Δ J ρ t Q} {c : Code .impure} {j : FVarId} (h : ¬ Code.jfv c j)
    (Jj : Impure.Trace → List Val → Prop)
    : Code.Wp sig Δ (J.set j Jj) ρ t Q c ↔ Code.Wp sig Δ J ρ t Q c := by
  have hJ : ∀ i, Code.jfv c i → J.set j Jj i = J i := fun _ hi =>
    JEnv.set_ne _ _ fun he => h (he ▸ hi)
  exact ⟨
    fun hw => hw.weaken (.refl _) (fun i _ _ hi => hJ i hi ▸ id) (fun _ _ => id) fun _ _ => rfl,
    fun hw =>
      hw.weaken (.refl _) (fun i _ _ hi => (hJ i hi).symm ▸ id) (fun _ _ => id) fun _ _ => rfl
  ⟩

/-! ## Join points -/

/-- Congruence of refinement for join point declarations. -/
theorem Impure.Code.Wp.jp_of_refine
    {sig Δ J ρ t Q} {j : FVarId} {n₁ n₂ : Name} {ps : Array (Param .impure)} {ty₁ ty₂ : Expr}
    {body₁ body₂ k₁ k₂ : Code .impure}
    (hb : ∀ Jj t' vs,
      vs.length = ps.size → Val.HasTys ps.toList vs
        → Code.Wp sig Δ (J.set j Jj) (ρ.bindAll ps.toList vs) t' Q body₁
        → Code.Wp sig Δ (J.set j Jj) (ρ.bindAll ps.toList vs) t' Q body₂)
    (hk : ∀ Jj, Code.Wp sig Δ (J.set j Jj) ρ t Q k₁ → Code.Wp sig Δ (J.set j Jj) ρ t Q k₂)
    : Code.Wp sig Δ J ρ t Q (.jp ⟨j, n₁, ps, ty₁, body₁⟩ k₁)
      → Code.Wp sig Δ J ρ t Q (.jp ⟨j, n₂, ps, ty₂, body₂⟩ k₂) := by
  simp only [Code.Wp.jp_iff]
  exact fun h Jj hJj =>
    hk Jj (h Jj fun t' vs hlen hty hb₁ => hJj t' vs hlen hty (hb Jj t' vs hlen hty hb₁))

/-- A join point declaration amounts to binding `j` to the arguments that enter it. -/
theorem Impure.Code.Wp.jp_iff_entry
    {sig Δ J ρ t Q} {j : FVarId} {n : Name} {ps : Array (Param .impure)} {ty : Expr}
    {body k : Code .impure}
    : Code.Wp sig Δ J ρ t Q (.jp ⟨j, n, ps, ty, body⟩ k)
      ↔ Code.Wp sig Δ (J.set j (Code.WpJp sig Δ J ρ Q j ps body)) ρ t Q k := ⟨
  fun | .jp _ hJj hk => hk.mono (.refl _) ((JEnv.Le.refl J).set j hJj) fun _ _ => id,
  .jp _ fun _ _ => id
⟩

/-! ## `cases` -/

theorem Impure.Val.DiscrOk.hasTy {tn : Name} {tag : Nat} {dv : Val} (h : dv.DiscrOk tn tag)
    : dv.HasTy (mkConst tn) :=
  h.1

theorem Impure.Val.DiscrOk.tag {tn : Name} {tag : Nat} {dv : Val} (h : dv.DiscrOk tn tag)
    : dv.tag? = some tag :=
  h.2.1

theorem Impure.Val.DiscrOk.not_ptr
    {tn : Name} {tag : Nat} {sv : ScalarVal} (h : (Val.scalar sv).DiscrOk tn tag)
    : ¬(Val.scalar sv).IsPtrKind :=
  h.2.2

theorem Cases.typeName_updateAlts (cs : Cases .impure) (alts : Array (Alt .impure))
    : (cs.updateAlts alts).typeName = cs.typeName := by
  cases cs; rfl

/-- The constructor alternatives for `tag` expect the shape of `dv`. -/
def CtorShapes (dv : Val) (tag : Nat) (alts : List (Alt .impure)) : Prop :=
  ∀ info k h, Alt.ctorAlt info k h ∈ alts → info.cidx = tag → dv.HasShape info

theorem CtorShapes.of_subset
    {dv : Val} {tag : Nat} {as bs : List (Alt .impure)}
    (h : ∀ a ∈ as, a ∈ bs) (hs : CtorShapes dv tag bs)
    : CtorShapes dv tag as := fun info k hk hm hc =>
  hs info k hk (h _ hm) hc

theorem CtorShapes.shapeClaim {dv : Val} {tag : Nat}
    : {alts : List (Alt .impure)} → CtorShapes dv tag alts → Alts.ShapeClaim dv tag alts
  | [], _ => trivial
  | .ctorAlt info k h :: alts, hs => by
    simp only [Alts.ShapeClaim]
    split
    · exact hs info k h List.mem_cons_self ‹_›
    · exact CtorShapes.shapeClaim (hs.of_subset fun _ => List.mem_cons_of_mem _)
  | .default _ :: alts, hs =>
    CtorShapes.shapeClaim (alts := alts) (hs.of_subset fun _ => List.mem_cons_of_mem _)
  | .alt _ _ _ h :: _, _ => nomatch h

theorem Alts.ShapeClaim.ctorShapes {dv : Val} {tag : Nat}
    : {alts : List (Alt .impure)} → CtorsNodup alts → Alts.ShapeClaim dv tag alts
      → CtorShapes dv tag alts
  | [], _, _ => fun _ _ _ hm => nomatch hm
  | .ctorAlt info k h :: alts, hnd, hs => by
    have hnd' : info.cidx ∉ alts.filterMap Alt.ctorIdx? ∧ CtorsNodup alts := by
      simpa [CtorsNodup, Alt.ctorIdx?] using hnd
    simp only [Alts.ShapeClaim] at hs
    intro info' k' h' hm hc
    rcases List.mem_cons.1 hm with he | hm
    · cases he; simpa [hc] using hs
    · split at hs
      · exact absurd (List.mem_filterMap.2 ⟨_, hm, by simp [Alt.ctorIdx?, *]⟩) hnd'.1
      · exact Alts.ShapeClaim.ctorShapes hnd'.2 hs info' k' h' hm hc
  | .default k :: alts, hnd, hs => by
    intro info' k' h' hm hc
    rcases List.mem_cons.1 hm with he | hm
    · cases he
    · rw [CtorsNodup, List.filterMap_cons_none rfl] at hnd
      exact Alts.ShapeClaim.ctorShapes hnd hs info' k' h' hm hc
  | .alt _ _ _ h :: _, _, _ => nomatch h

theorem Alts.ShapeClaim.findCtor {dv : Val} {tag : Nat}
    : {alts : List (Alt .impure)} → {k : Code .impure} → Alts.ShapeClaim dv tag alts
      → findCtorAlt tag alts = some k
      → ∃ info h, Alt.ctorAlt info k h ∈ alts ∧ info.cidx = tag ∧ dv.HasShape info
  | [], _, _, h => nomatch h
  | .ctorAlt info k' h' :: alts, k, hs, hf => by
    by_cases hc : info.cidx = tag
    · simp only [Alts.ShapeClaim, findCtorAlt_ctorAlt_cons, hc, ↓ reduceIte, Option.some.injEq]
        at hs hf
      subst hf
      exact ⟨info, h', List.mem_cons_self, hc, hs⟩
    · simp only [Alts.ShapeClaim, findCtorAlt_ctorAlt_cons, hc, ↓ reduceIte] at hs hf
      obtain ⟨i, hh, hm, hci, hsh⟩ := Alts.ShapeClaim.findCtor hs hf
      exact ⟨i, hh, List.mem_cons_of_mem _ hm, hci, hsh⟩
  | .default _ :: alts, _, hs, hf => by
    obtain ⟨i, hh, hm, hci, hsh⟩ := Alts.ShapeClaim.findCtor (alts := alts) hs hf
    exact ⟨i, hh, List.mem_cons_of_mem _ hm, hci, hsh⟩
  | .alt _ _ _ h :: _, _, _, _ => nomatch h

/--
The selected alternative is a constructor alternative for `tag` whose shape is claimed, or a
default alternative.
-/
theorem Alts.ShapeClaim.select
    {dv : Val} {tag : Nat} {alts : List (Alt .impure)} {k : Code .impure}
    (hs : Alts.ShapeClaim dv tag alts) (hsel : selectAlt tag alts = some k)
    : (∃ info h, Alt.ctorAlt info k h ∈ alts ∧ info.cidx = tag ∧ dv.HasShape info)
      ∨ Alt.default k ∈ alts := by
  unfold selectAlt at hsel
  split at hsel
  · cases hsel; exact .inl (hs.findCtor ‹_›)
  · exact .inr (findDefaultAlt_mem hsel)

theorem AltsRel.shapeClaim
    {R : Option CtorInfo → Code .impure → Code .impure → Prop} {dv₁ dv₂ : Val} {tag : Nat}
    (hsh : ∀ info, dv₁.HasShape info → dv₂.HasShape info)
    : {alts alts' : List (Alt .impure)} → AltsRel R alts alts' → Alts.ShapeClaim dv₁ tag alts
      → Alts.ShapeClaim dv₂ tag alts'
  | [], [], _ => id
  | .ctorAlt info k _ :: alts, .ctorAlt info' k' _ :: alts', h => by
    obtain ⟨⟨rfl, -⟩, hr⟩ := h
    simp only [Alts.ShapeClaim]
    split
    · exact hsh info
    · exact AltsRel.shapeClaim hsh hr
  | .default k :: alts, .default k' :: alts', h =>
    AltsRel.shapeClaim (alts := alts) (alts' := alts') hsh h.2
  | .ctorAlt .. :: _, .default _ :: _, h
  | .default _ :: _, .ctorAlt .. :: _, h =>
    nomatch h.1
  | .alt _ _ _ h :: _, _, _
  | _, .alt _ _ _ h :: _, _ =>
    nomatch h
  | [], _ :: _, h
  | _ :: _, [], h =>
    nomatch h

/--
Alternatives related pointwise, where the bodies of the first ones refine to those of the second,
for discriminants with the same shapes.
-/
theorem Alts.impureWp_of_altsRel
    {sig₁ sig₂ : Sigs} {Δ₁ Δ₂ : Env} {J₁ J₂ : JEnv} {ρ₁ ρ₂ : ValEnv} {t : Impure.Trace}
    {Q₁ Q₂ : Impure.Post} {dv₁ dv₂ : Val} {tag : Nat}
    (hsh : ∀ info, dv₁.HasShape info → dv₂.HasShape info)
    {R : Code .impure → Code .impure → Prop} {alts alts' : List (Alt .impure)}
    (hr : AltsRel (fun _ => R) alts alts')
    (hR : ∀ a ∈ alts, ∀ b ∈ alts',
      R a.getCode b.getCode → Code.Wp sig₁ Δ₁ J₁ ρ₁ t Q₁ a.getCode
        → Code.Wp sig₂ Δ₂ J₂ ρ₂ t Q₂ b.getCode)
    {k : Code .impure}
    (hs : Alts.ShapeClaim dv₁ tag alts) (hsel : selectAlt tag alts = some k)
    (hk : Code.Wp sig₁ Δ₁ J₁ ρ₁ t Q₁ k)
    : Alts.ShapeClaim dv₂ tag alts'
      ∧ ∃ k, selectAlt tag alts' = some k ∧ Code.Wp sig₂ Δ₂ J₂ ρ₂ t Q₂ k := by
  obtain ⟨-, k', hsel', hR'⟩ := hr.selectAlt hsel
  obtain ⟨a, ha, rfl⟩ := selectAlt_mem hsel
  obtain ⟨b, hb, rfl⟩ := selectAlt_mem hsel'
  exact ⟨hr.shapeClaim hsh hs, _, hsel', hR a ha b hb hR' hk⟩

theorem AltsRel.findCtorAlt_shapeClaim
    {R : Option CtorInfo → Code .impure → Code .impure → Prop} {dv : Val} {tag : Nat}
    : {alts alts' : List (Alt .impure)} → AltsRel R alts alts' → Alts.ShapeClaim dv tag alts
      → match Sem.findCtorAlt tag alts, Sem.findCtorAlt tag alts' with
        | some k, some k' => ∃ info, R (some info) k k' ∧ dv.HasShape info ∧ info.cidx = tag
        | none, none => True
        | _, _ => False
  | [], [], _, _ => by simp
  | .ctorAlt info k _ :: alts, .ctorAlt info' k' _ :: alts', h, hs => by
    obtain ⟨⟨rfl, hk⟩, hr⟩ := h
    by_cases hc : info.cidx = tag
    · simp only [Alts.ShapeClaim, findCtorAlt_ctorAlt_cons, hc, ite_true] at hs ⊢
      exact ⟨info, hk, hs, hc⟩
    · simp only [Alts.ShapeClaim, findCtorAlt_ctorAlt_cons, hc, ite_false] at hs ⊢
      exact hr.findCtorAlt_shapeClaim hs
  | .default k :: alts, .default k' :: alts', h, hs => by
    simp only [Alts.ShapeClaim, findCtorAlt_default_cons] at hs ⊢
    exact h.2.findCtorAlt_shapeClaim hs
  | .ctorAlt .. :: _, .default _ :: _, h, _
  | .default _ :: _, .ctorAlt .. :: _, h, _ =>
    nomatch h.1
  | .alt _ _ _ h :: _, _, _, _
  | _, .alt _ _ _ h :: _, _, _ =>
    nomatch h
  | [], _ :: _, h, _
  | _ :: _, [], h, _ =>
    nomatch h

/--
Related alternatives select related bodies; a selected constructor alternative has the claimed
shape.
-/
theorem AltsRel.selectAlt_shapeClaim
    {R : Option CtorInfo → Code .impure → Code .impure → Prop} {dv : Val} {tag : Nat}
    {alts alts' : List (Alt .impure)} {k : Code .impure} (hr : AltsRel R alts alts')
    (hs : Alts.ShapeClaim dv tag alts) (h : Sem.selectAlt tag alts = some k)
    : ∃ o k',
      Sem.selectAlt tag alts' = some k' ∧ R o k k'
        ∧ ∀ info, o = some info → dv.HasShape info ∧ info.cidx = tag := by
  have hc := hr.findCtorAlt_shapeClaim hs
  unfold Sem.selectAlt at h ⊢
  revert hc
  cases h₁ : Sem.findCtorAlt tag alts <;> cases h₂ : Sem.findCtorAlt tag alts'
    <;> simp only [h₁] at h <;> intro hc
  · obtain ⟨k', hk', hR'⟩ := hr.findDefaultAlt h
    exact ⟨none, k', hk', hR', nofun⟩
  · exact hc.elim
  · exact hc.elim
  · cases h
    obtain ⟨info, hR', hsh, hci⟩ := hc
    exact ⟨some info, _, rfl, hR', fun _ hi => by cases hi; exact ⟨hsh, hci⟩⟩

/-- A `cases` with pairwise distinct constructor indices. -/
theorem Impure.Code.Wp.cases_of
    {sig Δ J ρ t Q} {c : Cases .impure}
    (hnd : CtorsNodup c.alts.toList) (h : Code.Wp sig Δ J ρ t Q (.cases c))
    : ∃ dv tag k,
      ρ c.discr = some dv ∧ dv.DiscrOk c.typeName tag ∧ CtorShapes dv tag c.alts.toList
        ∧ selectAlt tag c.alts.toList = some k ∧ Code.Wp sig Δ J ρ t Q k := by
  rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
  cases h with
  | cases hd hs hsh hsel hk => exact ⟨_, _, _, hd, hs, hsh.ctorShapes hnd, hsel, hk⟩

theorem Impure.Code.Wp.cases_intro
    {sig Δ J ρ t Q} {c : Cases .impure} {dv : Val} {tag : Nat} {k : Code .impure}
    (hd : ρ c.discr = some dv) (hs : dv.DiscrOk c.typeName tag)
    (hsh : CtorShapes dv tag c.alts.toList) (hsel : selectAlt tag c.alts.toList = some k)
    (hk : Code.Wp sig Δ J ρ t Q k)
    : Code.Wp sig Δ J ρ t Q (.cases c) := by
  rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
  exact .cases hd hs hsh.shapeClaim hsel hk

/--
Refinement of a `cases` whose alternatives are replaced pointwise by refinements; the refinement of
a constructor alternative may use that the discriminant has the shape and tag of its constructor.
-/
theorem Impure.Code.Wp.cases_of_altsRel_shape
    {sig Δ t Q} {J₁ J₂ : JEnv} {ρ₁ ρ₂ : ValEnv}
    {R : Option CtorInfo → Code .impure → Code .impure → Prop} {c c' : Cases .impure}
    (htn : c'.typeName = c.typeName) (hd : ρ₂ c'.discr = ρ₁ c.discr)
    (hr : AltsRel R c.alts.toList c'.alts.toList)
    (hR : ∀ o, ∀ a ∈ c.alts.toList, ∀ b ∈ c'.alts.toList,
      R o a.getCode b.getCode
        → (∀ info,
          o = some info → ∃ dv, ρ₁ c.discr = some dv ∧ dv.HasShape info ∧ dv.tag? = some info.cidx)
        → Code.Wp sig Δ J₁ ρ₁ t Q a.getCode
        → Code.Wp sig Δ J₂ ρ₂ t Q b.getCode)
    : Code.Wp sig Δ J₁ ρ₁ t Q (.cases c) → Code.Wp sig Δ J₂ ρ₂ t Q (.cases c') := by
  rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
  rcases c' with ⟨tn', rt', d', ⟨alts'⟩⟩
  obtain rfl : tn' = tn := htn
  intro h
  cases h with
  | cases hd₁ hs hsh hsel hk =>
    obtain ⟨o, k', hsel', hR', ho⟩ := hr.selectAlt_shapeClaim hsh hsel
    obtain ⟨a, ha, rfl⟩ := selectAlt_mem hsel
    obtain ⟨b, hb, rfl⟩ := selectAlt_mem hsel'
    refine .cases (hd.trans hd₁) hs (hr.shapeClaim (fun _ => id) hsh) hsel'
      (hR o a ha b hb hR' (fun info hi => ⟨_, hd₁, (ho info hi).1, ?_⟩) hk)
    rw [(ho info hi).2]
    exact hs.tag

/-- Refinement of a `cases` whose alternatives are replaced pointwise by refinements. -/
theorem Impure.Code.Wp.cases_of_altsRel
    {sig Δ t Q} {J₁ J₂ : JEnv} {ρ₁ ρ₂ : ValEnv} {R : Code .impure → Code .impure → Prop}
    {c : Cases .impure} {c' : Cases .impure} (htn : c'.typeName = c.typeName)
    (hd : ρ₂ c'.discr = ρ₁ c.discr) (hr : AltsRel (fun _ => R) c.alts.toList c'.alts.toList)
    (hR : ∀ a ∈ c.alts.toList, ∀ b ∈ c'.alts.toList,
      R a.getCode b.getCode → Code.Wp sig Δ J₁ ρ₁ t Q a.getCode → Code.Wp sig Δ J₂ ρ₂ t Q b.getCode)
    : Code.Wp sig Δ J₁ ρ₁ t Q (.cases c) → Code.Wp sig Δ J₂ ρ₂ t Q (.cases c') :=
  Code.Wp.cases_of_altsRel_shape htn hd hr fun _ a ha b hb hab _ => hR a ha b hb hab

/-! ## Declarations -/

/--
`Impure.Decl.wp` carries over to a declaration with the same name, parameters and type whose body
refines the body of `decl₁`, and that is `extern` if `decl₁` is, with a call to it that refines the
call to `decl₁`.
-/
theorem Impure.Decl.wp_of_body
    {sig₁ sig₂ : Sigs} {Δ₁ Δ₂ : Env} {decl₁ decl₂ : Decl .impure} {args : List Val}
    {t : Impure.Trace} {Q : Impure.Post}
    (hn : decl₂.name = decl₁.name) (hp : decl₂.params = decl₁.params) (ht : decl₂.type = decl₁.type)
    (hc : ∀ c₁,
      decl₁.value = .code c₁
        → ∃ c₂,
          decl₂.value = .code c₂
            ∧ ∀ K,
              Code.Wp sig₁ Δ₁ JEnv.empty (ValEnv.empty.bindAll decl₁.params.toList args) t K c₁
                → Code.Wp sig₂ Δ₂ JEnv.empty (ValEnv.empty.bindAll decl₁.params.toList args) t K c₂)
    (he : ∀ e, decl₁.value = .extern e → decl₂.value = .extern e)
    (hcall : ∀ K, Impure.Call sig₁ Δ₁ decl₁.name args t K → Impure.Call sig₂ Δ₂ decl₁.name args t K)
    : Decl.wp sig₁ Δ₁ decl₁ args t Q → Decl.wp sig₂ Δ₂ decl₂ args t Q := by
  unfold Decl.wp
  rw [hn, hp, ht]
  refine fun ⟨hty, h⟩ => ⟨hty, ?_⟩
  revert h
  rcases hv₁ : decl₁.value with c₁ | e
  · obtain ⟨c₂, hv₂, hw⟩ := hc c₁ hv₁
    rw [hv₂]
    exact hw _
  · rw [he e hv₁]
    exact hcall _

/-- `Impure.Decl.wp` carries over to a declaration whose body is that of `decl₁` mapped by `f`. -/
theorem Impure.Decl.wp_of_mapCode
    {sig₁ sig₂ : Sigs} {Δ₁ Δ₂ : Env} {decl₁ decl₂ : Decl .impure} {args : List Val}
    {t : Impure.Trace} {Q : Impure.Post} {f : Code .impure → Code .impure}
    (hn : decl₂.name = decl₁.name) (hp : decl₂.params = decl₁.params) (ht : decl₂.type = decl₁.type)
    (hv : decl₂.value = decl₁.value.mapCode f)
    (hcall : ∀ K, Impure.Call sig₁ Δ₁ decl₁.name args t K → Impure.Call sig₂ Δ₂ decl₁.name args t K)
    (hc : ∀ c,
      decl₁.value = .code c
        → ∀ K,
          Code.Wp sig₁ Δ₁ JEnv.empty (ValEnv.empty.bindAll decl₁.params.toList args) t K c
            → Code.Wp sig₂ Δ₂ JEnv.empty (ValEnv.empty.bindAll decl₁.params.toList args) t K (f c))
    : Decl.wp sig₁ Δ₁ decl₁ args t Q → Decl.wp sig₂ Δ₂ decl₂ args t Q :=
  Decl.wp_of_body hn hp ht
    (fun c h => ⟨f c, by rw [hv, h]; rfl, hc c h⟩)
    (fun e h => by rw [hv, h]; rfl)
    hcall

end Lean.Compiler.LCNF.Sem
