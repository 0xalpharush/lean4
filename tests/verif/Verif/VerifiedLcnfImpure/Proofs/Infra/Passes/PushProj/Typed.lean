module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedRen
import all Lean.Compiler.LCNF.Basic

/-!
`pushProj` keeps the typing before `explicitBoxing` (`Code.ImpureTypedInv`), an instance of
`PushClosed` of `Proofs/Infra/Passes/PushProj/Code.lean`: moving a projection into the alternatives
that use it keeps the code typed in every context (`IRefines`). The input of `pushProj` has no
`reset` or `reuse`, so the variables that the join point bodies read do not matter for the typing.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec.Refine

open Sem InternalizeSpec

/-! ## Join points with the same parameters -/

/-- `JK'` knows the join points of `JK`, with the same parameters. -/
def JPreCtx.SameParams (JK JK' : JPreCtx) : Prop :=
  ∀ j, (JK j).map (·.params) = (JK' j).map (·.params)

theorem JPreCtx.SameParams.set
    {JK JK' : JPreCtx} (h : JPreCtx.SameParams JK JK')
    (j : FVarId)
    {jp jp' : JPre} (hp : jp.params = jp'.params)
    : JPreCtx.SameParams (JK.set j jp) (JK'.set j jp') := by
  intro j'
  by_cases hj : j' = j <;> simp [JPreCtx.set, hj, hp, h j']

section SameParams

variable {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {retTy : Expr}

mutual

/-- Without `reset` and `reuse`, the typing does not depend on what the join point bodies read. -/
theorem Code.ImpureTypedInv.sameParams (hb : st.borrows = false)
    : ∀ (c : Code .impure) {JK JK' : JPreCtx} {K : KCtx} {E : FVarId → Prop},
      Code.LetValuesNoMemory c → JPreCtx.SameParams JK JK' → Code.ImpureTypedInv st S R retTy JK K E c
        → Code.ImpureTypedInv st S R retTy JK' K E c
  | .let decl k, JK, JK', K, E, hpre, hJ, h => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hx, hty, hv, -, -, hcst, hk⟩ := h
    refine ⟨
        hx,
        hty,
        hv,
        fun n y hh he => ?_,
        fun w info u as hh he => ?_,
        hcst,
        Code.ImpureTypedInv.sameParams hb k hpre.2 hJ hk
      ⟩
      <;> · have : LetValue.NoMemory decl.value := hpre.1; rw [he] at this; exact this.elim
  | .jp ⟨j, n, ps, t, b⟩ k, JK, JK', K, E, hpre, hJ, h => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hj, hps, hnd, hb', hk⟩ := h
    refine ⟨
      ?_,
      hps,
      hnd,
      Code.ImpureTypedInv.sameParams hb b hpre.2.1 hJ hb',
      Code.ImpureTypedInv.sameParams hb k hpre.2.2
        (hJ.set j (jp := ⟨ps, fun x => Code.LiveIn JK.live b x ∧ x ∉ ps.toList.map (·.fvarId)⟩) rfl)
        hk
    ⟩
    have := hJ j
    rw [hj] at this
    cases h' : JK' j
    · rfl
    · rw [h'] at this; cases this
  | .jmp j as, JK, JK', K, E, _, hJ, h => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨jp, hjp, hsz, hfit, -⟩ := h
    have := hJ j
    rw [hjp] at this
    cases h' : JK' j with
    | none => rw [h'] at this; cases this
    | some jp' =>
      rw [h'] at this
      simp only [Option.map_some, Option.some.injEq] at this
      exact ⟨jp', rfl, this ▸ hsz, this ▸ hfit, by simp [hb]⟩
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, JK, JK', K, E, hpre, hJ, h => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hne, i, hi, hk, hig, hsc, hte, halts⟩ := h
    exact ⟨hne, i, hi, hk, hig, hsc, hte, Alts.ImpureTypedInv.sameParams hb alts hpre.2 hJ halts⟩
  | .return _, _, _, _, _, _, _, h
  | .unreach _, _, _, _, _, _, _, h =>
    h
  | .sset x _ _ y ty k _, JK, JK', K, E, hpre, hJ, h => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hk⟩ := h
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, Code.ImpureTypedInv.sameParams hb k hpre.2 hJ hk⟩
  | .uset x _ y k _, JK, JK', K, E, hpre, hJ, h => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨h₁, h₂, h₃, h₄, h₅, hk⟩ := h
    exact ⟨h₁, h₂, h₃, h₄, h₅, Code.ImpureTypedInv.sameParams hb k hpre.2 hJ hk⟩
  | .oset .., _, _, _, _, _, _, h
  | .setTag .., _, _, _, _, _, _, h
  | .inc .., _, _, _, _, _, _, h
  | .dec .., _, _, _, _, _, _, h
  | .del .., _, _, _, _, _, _, h
  | .fun .., _, _, _, _, _, _, h => by
    simp only [Code.ImpureTypedInv] at h

theorem Alts.ImpureTypedInv.sameParams (hb : st.borrows = false)
    : ∀ (alts : List (Alt .impure)) {JK JK' : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId}
        {rf : Bool},
      Alts.LetValuesNoMemory alts → JPreCtx.SameParams JK JK'
        → Alts.ImpureTypedInv st S R retTy JK K E d rf alts
        → Alts.ImpureTypedInv st S R retTy JK' K E d rf alts
  | [], _, _, _, _, _, _, _, _, h => h
  | .ctorAlt info k _ :: alts, JK, JK', K, E, d, rf, hpre, hJ, h => by
    simp only [Alts.ImpureTypedInv] at h ⊢
    obtain ⟨hk, hrest⟩ := h
    exact ⟨
      Code.ImpureTypedInv.sameParams hb k hpre.1 hJ hk,
      Alts.ImpureTypedInv.sameParams hb alts hpre.2 hJ hrest
    ⟩
  | .default k :: alts, JK, JK', K, E, d, rf, hpre, hJ, h => by
    simp only [Alts.ImpureTypedInv] at h ⊢
    exact ⟨
      Code.ImpureTypedInv.sameParams hb k hpre.1 hJ h.1,
      Alts.ImpureTypedInv.sameParams hb alts hpre.2 hJ h.2
    ⟩
  | .alt .. :: _, _, _, _, _, _, _, _, _, h => by simp only [Alts.ImpureTypedInv] at h

end

end SameParams

/-! ## Contexts -/

theorem KCtx.refine_none {K : KCtx} {x d : FVarId} {info : CtorInfo} (h : K x = none)
    : K.refine d info x = none := by
  rw [KCtx.refine_eq]
  split
  · grind [KCtx.set_apply]
  · exact h

theorem KCtx.refine_bind
    {K : KCtx} {d x : FVarId} {info : CtorInfo} (hne : d ≠ x)
    (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u : Prop)
    : (K.bind x ty kind ctor? u).refine d info = (K.refine d info).bind x ty kind ctor? u := by
  have hd : K.bind x ty kind ctor? u d = K d := by simp [KCtx.bind, KCtx.set_apply, hne]
  rw [KCtx.refine_eq, KCtx.refine_eq, hd]
  cases K d with
  | none => rfl
  | some i =>
    simp only
    split
    · rfl
    · funext y
      by_cases hy : y = d
      · subst hy; simp [KCtx.bind, KCtx.set_apply, hne]
      · simp_all [KCtx.bind, KCtx.set_apply]

theorem KCtx.Le.forget
    {K : KCtx} {x : FVarId} (hx : K x = none)
    (Z : FVarId → Prop) (hz : Z x)
    (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u : Prop)
    : KCtx.Le Z (K.bind x ty kind ctor? u) K := by
  intro y
  by_cases hy : y = x
  · grind
  · simp only [KCtx.bind, KCtx.set_apply, hy, ↓ reduceIte]
    exact KCtx.Le.refl Z K y

theorem KCtx.Le.bindU
    (K : KCtx) (x : FVarId) (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u u' : Prop)
    (Z : FVarId → Prop)
    : KCtx.Le Z (K.bind x ty kind ctor? u) (K.bind x ty kind ctor? u') :=
  ((KCtx.Le.refl (fun _ => False) K).bind x ty kind ctor? u u').mono_Z fun _ h => h.1.elim

/-- A projection stays typed when the variable it projects from stays projectable. -/
theorem LetValue.ImpureTypedInv.of_projectable
    {st st' : ImpureStage} {S : Sigs} {K K' : KCtx} {ty : Expr} {v : LetValue .impure}
    (hv : IsProj v) (h : LetValue.ImpureTypedInv st S K ty v)
    (hr : ∀ y, LetValue.fv v y → K.Projectable y → K'.Projectable y)
    : LetValue.ImpureTypedInv st' S K' ty v := by
  cases v <;> simp only [IsProj] at hv
  · exact ⟨h.1, hr _ rfl h.2⟩
  · exact ⟨h.1, hr _ rfl h.2⟩
  · exact ⟨h.1, hr _ rfl h.2⟩

theorem IsProj.not_persistent {v : LetValue .impure} (hv : IsProj v)
    : LetValue.rcKind v ≠ .persistent := by
  cases v <;> simp [IsProj, LetValue.rcKind] at hv ⊢

theorem IsProj.nextExcl {v : LetValue .impure} (hv : IsProj v) (E : FVarId → Prop) (x y : FVarId)
    : ¬ LetValue.nextExclImpure E x v y := by
  rintro (⟨-, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ | ⟨_, _, _, rfl, -⟩) <;> exact hv

/-! ## Refinement of the typing -/

/-- `T` is typed in every context that types `S`, and has no `let` values that `S` lacks. -/
structure IRefines (S T : Code .impure) : Prop where
  typed
    : Code.PreRC S
      → ∀ (st : ImpureStage) (Sg : Sigs) (R : FVarId → Prop) (retTy : Expr) (JK : JPreCtx) (K : KCtx)
          (E : FVarId → Prop),
        st.borrows = false → Code.ImpureTypedInv st Sg R retTy JK K E S
          → Code.ImpureTypedInv st Sg R retTy JK K E T
  hasLet : ∀ p, Code.HasLet p T → Code.HasLet p S

theorem IRefines.refl (c : Code .impure) : IRefines c c :=
  ⟨fun _ _ _ _ _ _ _ _ _ => id, fun _ => id⟩

theorem IRefines.trans
    {a b c : Code .impure} (h₁ : IRefines a b) (h₁' : Preserves a b) (h₂ : IRefines b c)
    : IRefines a c := ⟨
  fun hp st Sg R retTy JK K E hb h =>
    h₂.typed (h₁'.preRC hp) st Sg R retTy JK K E hb (h₁.typed hp st Sg R retTy JK K E hb h),
  fun p h => h₁.hasLet p (h₂.hasLet p h)
⟩

theorem IRefines.attach (d : CodeDecl .impure) {T T' : Code .impure} (h : IRefines T T')
    : IRefines (attachCodeDecl d T) (attachCodeDecl d T') := by
  refine ⟨fun hp st Sg R retTy JK K E hb hw => ?_, fun p hl => ?_⟩
  · cases d with
    | «let» decl =>
      simp only [attachCodeDecl, Code.ImpureTypedInv] at hw ⊢
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hk⟩ := hw
      have hpk : Code.PreRC T := ⟨hp.1.2, hp.2.2⟩
      refine ⟨
          h₁,
          h₂,
          h₃,
          fun n y hh he => ?_,
          fun w info u as hh he => ?_,
          fun hc hr => h₆ hc (by rw [Code.resetTarget_iff_hasLet] at hr ⊢; exact h.hasLet _ hr),
          h.typed hpk st Sg R retTy _ _ _ hb hk
        ⟩
        <;> · have : LetValue.NoMemory decl.value := hp.2.1; rw [he] at this; exact this.elim
    | jp decl =>
      rcases decl with ⟨j, n, ps, t, b⟩
      simp only [attachCodeDecl, Code.ImpureTypedInv] at hw hp ⊢
      obtain ⟨h₁, h₂, h₃, h₄, hk⟩ := hw
      rw [Code.PreRC, Code.noRC_jp, Code.letValuesNoMemory_jp] at hp
      exact ⟨h₁, h₂, h₃, h₄, h.typed ⟨hp.1.2, hp.2.2⟩ st Sg R retTy _ _ _ hb hk⟩
    | sset =>
      simp only [attachCodeDecl, Code.ImpureTypedInv] at hw ⊢
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hk⟩ := hw
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h.typed ⟨hp.1.2, hp.2.2⟩ st Sg R retTy _ _ _ hb hk⟩
    | uset =>
      simp only [attachCodeDecl, Code.ImpureTypedInv] at hw ⊢
      obtain ⟨h₁, h₂, h₃, h₄, h₅, hk⟩ := hw
      exact ⟨h₁, h₂, h₃, h₄, h₅, h.typed ⟨hp.1.2, hp.2.2⟩ st Sg R retTy _ _ _ hb hk⟩
    | oset | setTag | inc | dec | del => simp only [attachCodeDecl, Code.ImpureTypedInv] at hw
    | «fun» _ h => nomatch h
  · cases d with
    | «let» decl => simp only [attachCodeDecl, Code.HasLet] at hl ⊢; exact hl.imp_right (h.hasLet p)
    | jp decl =>
      rcases decl with ⟨j, n, ps, t, b⟩
      simp only [attachCodeDecl, Code.HasLet] at hl ⊢
      exact hl.imp_right (h.hasLet p)
    | oset | uset | sset | setTag | inc | dec | del =>
      simp only [attachCodeDecl, Code.HasLet] at hl ⊢; exact h.hasLet p hl
    | «fun» _ h => nomatch h

theorem IRefines.jpBody
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k : Code .impure}
    (h : IRefines b b')
    : IRefines (.jp ⟨j, n, ps, t, b⟩ k) (.jp ⟨j, n, ps, t, b'⟩ k) := by
  refine ⟨fun hp st Sg R retTy JK K E hb hw => ?_, fun p hl => ?_⟩
  · simp only [Code.ImpureTypedInv] at hw ⊢
    obtain ⟨h₁, h₂, h₃, h₄, hk⟩ := hw
    rw [Code.PreRC, Code.noRC_jp, Code.letValuesNoMemory_jp] at hp
    exact ⟨
      h₁,
      h₂,
      h₃,
      h.typed ⟨hp.1.1, hp.2.1⟩ st Sg R retTy _ _ _ hb h₄,
      Code.ImpureTypedInv.sameParams hb k hp.2.2
        (JPreCtx.SameParams.set
          (fun _ => rfl)
          j (jp := ⟨ps, fun x => Code.LiveIn JK.live b x ∧ x ∉ ps.toList.map (·.fvarId)⟩) rfl)
        hk
    ⟩
  · simp only [Code.HasLet] at hl ⊢; exact hl.imp_left (h.hasLet p)

theorem Alts.ImpureTypedInv.of_altsRel
    {st : ImpureStage} {Sg : Sigs} {R : FVarId → Prop} {retTy : Expr} {JK : JPreCtx}
    {E : FVarId → Prop} {d : FVarId} {rf : Bool} (hb : st.borrows = false)
    : ∀ {alts alts' : List (Alt .impure)} {K : KCtx},
      AltsRel (fun _ => IRefines) alts alts' → Alts.LetValuesNoMemory alts → Alts.NoRC alts
        → Alts.ImpureTypedInv st Sg R retTy JK K E d rf alts
        → Alts.ImpureTypedInv st Sg R retTy JK K E d rf alts'
  | [], [], _, _, _, _, h => h
  | .ctorAlt info k _ :: alts, .ctorAlt info' k' _ :: alts', K, hr, hp, hn, h => by
    simp only [AltsRel, AltRel] at hr
    obtain ⟨⟨rfl, hk⟩, hr⟩ := hr
    simp only [Alts.ImpureTypedInv, Alts.LetValuesNoMemory, Alts.NoRC] at h hp hn ⊢
    exact ⟨
      hk.typed ⟨hn.1, hp.1⟩ st Sg R retTy _ _ _ hb h.1,
      Alts.ImpureTypedInv.of_altsRel hb hr hp.2 hn.2 h.2
    ⟩
  | .default k :: alts, .default k' :: alts', K, hr, hp, hn, h => by
    simp only [AltsRel, AltRel] at hr
    simp only [Alts.ImpureTypedInv, Alts.LetValuesNoMemory, Alts.NoRC] at h hp hn ⊢
    exact ⟨
      hr.1.typed ⟨hn.1, hp.1⟩ st Sg R retTy _ _ _ hb h.1,
      Alts.ImpureTypedInv.of_altsRel hb hr.2 hp.2 hn.2 h.2
    ⟩
  | [], _ :: _, _, hr, _, _, _
  | _ :: _, [], _, hr, _, _, _ => by
    simp [AltsRel] at hr
  | .ctorAlt .. :: _, .default .. :: _, _, hr, _, _, _
  | .default .. :: _, .ctorAlt .. :: _, _, hr, _, _, _ => by
    simp [AltsRel, AltRel] at hr
  | .alt .. :: _, _ :: _, _, _, _, _, h => by
    simp [Alts.ImpureTypedInv] at h
  | _ :: _, .alt .. :: _, _, hr, _, _, _ => by
    rename_i a _ _ _ _; cases a <;> simp [AltsRel, AltRel] at hr

theorem AltsRel.hasLet
    {R : Option CtorInfo → Code .impure → Code .impure → Prop} {p : LetValue .impure → Prop}
    (hR : ∀ o k k', R o k k' → Code.HasLet p k' → Code.HasLet p k)
    : ∀ {alts alts' : List (Alt .impure)},
      AltsRel R alts alts' → Alts.HasLet p alts' → Alts.HasLet p alts
  | [], [], _, h => h
  | .ctorAlt _ k _ :: alts, .ctorAlt _ k' _ :: alts', hr, h
  | .default k :: alts, .default k' :: alts', hr, h => by
    simp only [AltsRel, AltRel] at hr
    simp only [Alts.HasLet] at h ⊢
    first
    | exact h.imp (hR _ k k' hr.1.2) (AltsRel.hasLet hR hr.2)
    | exact h.imp (hR _ k k' hr.1) (AltsRel.hasLet hR hr.2)
  | [], _ :: _, hr, _
  | _ :: _, [], hr, _ => by
    simp [AltsRel] at hr
  | .ctorAlt .. :: _, .default .. :: _, hr, _
  | .default .. :: _, .ctorAlt .. :: _, hr, _ => by
    simp [AltsRel, AltRel] at hr
  | .alt .. :: _, _ :: _, hr, _ => by rename_i b _ _; cases b <;> simp [AltsRel, AltRel] at hr
  | _ :: _, .alt .. :: _, hr, _ => by rename_i a _ _ _; cases a <;> simp [AltsRel, AltRel] at hr

theorem IRefines.cases
    {cs : Cases .impure} {alts' : Array (Alt .impure)}
    (h : AltsRel (fun _ => IRefines) cs.alts.toList alts'.toList)
    : IRefines (.cases cs) (.cases (cs.updateAlts alts')) := by
  rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
  rcases alts' with ⟨alts'⟩
  simp only [Cases.alts] at h
  refine ⟨fun hp st Sg R retTy JK K E hb hw => ?_, fun p hl => ?_⟩
  · simp only [Cases.updateAlts, Code.ImpureTypedInv] at hw ⊢
    obtain ⟨hne, i, hi, hk, hig, hsc, hte, halts⟩ := hw
    refine ⟨
      fun hc hnil => hne hc ?_,
      i,
      hi,
      hk,
      hig,
      hsc,
      hte,
      Alts.ImpureTypedInv.of_altsRel hb h hp.2.2 hp.1.2 halts
    ⟩
    subst hnil
    cases alts <;> simp_all [AltsRel]
  · simp only [Cases.updateAlts, Code.HasLet] at hl ⊢
    exact AltsRel.hasLet (fun _ k k' hr => hr.hasLet p) h hl

/-! ## Moving a projection into the alternatives -/

section Sink

variable {st : ImpureStage} {Sg : Sigs} {R : FVarId → Prop} {retTy : Expr} {b : LetDecl .impure}

/-- The context after `let b`. -/
abbrev bindLet (Sg : Sigs) (R : FVarId → Prop) (K : KCtx) (b : LetDecl .impure) : KCtx :=
  K.bind b.fvarId (LetValue.effTy Sg b.type b.value) (LetValue.rcKind b.value)
    (LetValue.ctor? b.value) (LetValue.UnownedImpure R K b.fvarId b.value)

theorem sinkAlts_typed
    (hb : st.borrows = false) (hp : IsProj b.value)
    {JK : JPreCtx} {K : KCtx} {d : FVarId} {rf : Bool} (hbK : K b.fvarId = none) (hd : d ≠ b.fvarId)
    (hty : KnownImpureTy b.type) (hv : LetValue.ImpureTypedInv st Sg K b.type b.value)
    : ∀ {alts alts' : List (Alt .impure)},
      AltsRel (fun _ => SinkRel b) alts alts'
        → Alts.ImpureTypedInv st Sg R retTy JK (bindLet Sg R K b) (fun _ => False) d rf alts
        → Alts.ImpureTypedInv st Sg R retTy JK K (fun _ => False) d rf alts'
  | [], [], _, h => h
  | .ctorAlt info k _ :: alts, .ctorAlt info' k' _ :: alts', hr, h => by
    simp only [AltsRel, AltRel] at hr
    obtain ⟨⟨rfl, hk⟩, hr⟩ := hr
    simp only [Alts.ImpureTypedInv] at h ⊢
    obtain ⟨hkt, hrest⟩ := h
    refine ⟨?_, sinkAlts_typed hb hp hbK hd hty hv hr hrest⟩
    rcases hk with hk | ⟨hk, hnf⟩ <;> subst k'
    · simp only [Code.ImpureTypedInv]
      cases rf
      · simp only [Bool.false_eq_true, ↓ reduceIte] at hkt ⊢
        exact ⟨
          hbK,
          hty,
          LetValue.ImpureTypedInv.of_projectable hp hv fun _ _ h => h,
          fun n y hh he => by rw [he] at hp; exact hp.elim,
          fun w info u as hh he => by rw [he] at hp; exact hp.elim,
          fun h => absurd h hp.not_persistent,
          Code.ImpureTypedInv.mono hb (Sigs.SameTypes.refl Sg) k hkt (KCtx.Le.refl (fun _ => False) _)
            (JPreCtx.Le.refl JK)
            (fun _ h => False.elim h)
            fun _ h => False.elim h
        ⟩
      · simp only [↓ reduceIte] at hkt ⊢
        refine ⟨
          KCtx.refine_none hbK,
          hty,
          LetValue.ImpureTypedInv.of_projectable hp hv fun _ _ h => KCtx.Projectable.refine h info,
          fun n y hh he => by rw [he] at hp; exact hp.elim,
          fun w info u as hh he => by rw [he] at hp; exact hp.elim,
          fun h => absurd h hp.not_persistent,
          ?_
        ⟩
        rw [KCtx.refine_bind hd] at hkt
        exact Code.ImpureTypedInv.mono hb (Sigs.SameTypes.refl Sg) k hkt (KCtx.Le.bindU _ _ _ _ _ _ _ _)
          (JPreCtx.Le.refl JK)
          (fun _ h => False.elim h)
          fun _ h => False.elim h
    · cases rf
      · simp only [Bool.false_eq_true, ↓ reduceIte] at hkt ⊢
        exact Code.ImpureTypedInv.mono hb (Sigs.SameTypes.refl Sg) k hkt
          (KCtx.Le.forget hbK (· = b.fvarId) rfl _ _ _ _) (JPreCtx.Le.refl JK)
          (fun _ h => False.elim h)
          fun _ h => h ▸ hnf
      · simp only [↓ reduceIte] at hkt ⊢
        exact Code.ImpureTypedInv.mono hb (Sigs.SameTypes.refl Sg) k hkt
          ((KCtx.Le.forget hbK (· = b.fvarId) rfl _ _ _ _).refine d info) (JPreCtx.Le.refl JK)
          (fun _ h => False.elim h)
          fun _ h => h ▸ hnf
  | .default k :: alts, .default k' :: alts', hr, h => by
    simp only [AltsRel, AltRel] at hr
    obtain ⟨hk, hr⟩ := hr
    simp only [Alts.ImpureTypedInv] at h ⊢
    obtain ⟨hkt, hrest⟩ := h
    refine ⟨?_, sinkAlts_typed hb hp hbK hd hty hv hr hrest⟩
    rcases hk with hk | ⟨hk, hnf⟩ <;> subst k'
    · simp only [Code.ImpureTypedInv]
      exact ⟨
        hbK,
        hty,
        LetValue.ImpureTypedInv.of_projectable hp hv fun _ _ h => h,
        fun n y hh he => by rw [he] at hp; exact hp.elim,
        fun w info u as hh he => by rw [he] at hp; exact hp.elim,
        fun h => absurd h hp.not_persistent,
        Code.ImpureTypedInv.mono hb (Sigs.SameTypes.refl Sg) k hkt (KCtx.Le.refl (fun _ => False) _)
          (JPreCtx.Le.refl JK)
          (fun _ h => False.elim h)
          fun _ h => False.elim h
      ⟩
    · exact Code.ImpureTypedInv.mono hb (Sigs.SameTypes.refl Sg) k hkt
        (KCtx.Le.forget hbK (· = b.fvarId) rfl _ _ _ _) (JPreCtx.Le.refl JK)
        (fun _ h => False.elim h)
        fun _ h => h ▸ hnf
  | [], _ :: _, hr, _
  | _ :: _, [], hr, _ => by
    simp [AltsRel] at hr
  | .ctorAlt .. :: _, .default .. :: _, hr, _
  | .default .. :: _, .ctorAlt .. :: _, hr, _ => by
    simp [AltsRel, AltRel] at hr
  | .alt .. :: _, _ :: _, _, h => by simp [Alts.ImpureTypedInv] at h
  | _ :: _, .alt .. :: _, hr, _ => by rename_i a _ _ _; cases a <;> simp [AltsRel, AltRel] at hr

theorem sink_typed
    (hb : st.borrows = false) (hp : IsProj b.value)
    {cs : Cases .impure} {alts' : Array (Alt .impure)}
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : ∀ (L : List (CodeDecl .impure)),
      SinkPast b L → (∀ d, CodeDecl.let d ∈ L → IsProj d.value)
        → ∀ (JK : JPreCtx) (K : KCtx) (E : FVarId → Prop),
          Code.ImpureTypedInv st Sg R retTy JK K E (.let b (L.foldr attachCodeDecl (.cases cs)))
            → Code.ImpureTypedInv st Sg R retTy JK K E
              (L.foldr attachCodeDecl (.cases (cs.updateAlts alts')))
  | [], _, _, JK, K, E, h => by
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rcases alts' with ⟨alts'⟩
    simp only [Cases.alts, Cases.discr] at halts hd
    simp only [List.foldr_nil, Code.ImpureTypedInv, Cases.updateAlts] at h ⊢
    obtain ⟨hbK, hty, hv, -, -, -, hne, i, hi, hk, hig, hsc, hte, halts'⟩ := h
    have hdi : K d = some i := by simpa [KCtx.bind, KCtx.set_apply, hd] using hi
    refine ⟨
      fun hc hnil => hne hc ?_,
      i,
      hdi,
      hk,
      hig,
      hsc,
      hte,
      sinkAlts_typed hb hp hbK hd hty hv halts halts'
    ⟩
    subst hnil
    cases alts <;> simp_all [AltsRel]
  | e :: L, hL, hP, JK, K, E, h => by
    obtain ⟨d, rfl, hne, hbv, hdv⟩ := hL e List.mem_cons_self
    have hdp := hP d List.mem_cons_self
    simp only [List.foldr_cons, attachCodeDecl, Code.ImpureTypedInv] at h ⊢
    obtain ⟨hbK, hbty, hbt, -, -, -, hdK, hdty, hdt, -, -, -, hk⟩ := h
    have hdt : LetValue.ImpureTypedInv st Sg (bindLet Sg R K b) d.type d.value := hdt
    have hbt : LetValue.ImpureTypedInv st Sg K b.type b.value := hbt
    have hdK' : K d.fvarId = none := by simpa [KCtx.bind, KCtx.set_apply, hne] using hdK
    refine ⟨
      hdK',
      hdty,
      LetValue.ImpureTypedInv.of_projectable hdp hdt fun y hy hr => ?_,
      fun n y hh he => by rw [he] at hdp; exact hdp.elim,
      fun w info u as hh he => by rw [he] at hdp; exact hdp.elim,
      fun h => absurd h hdp.not_persistent,
      ?_
    ⟩
    · obtain ⟨i, hi, hk⟩ := hr
      have hyb : y ≠ b.fvarId := by rintro rfl; exact hdv hy
      exact ⟨i, by simpa [KCtx.bind, KCtx.set_apply, hyb] using hi, hk⟩
    refine sink_typed hb hp hd halts L
      (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))
      (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd'))
      JK _ _ ?_
    simp only [Code.ImpureTypedInv]
    refine ⟨
      ?_,
      hbty,
      LetValue.ImpureTypedInv.of_projectable hp hbt fun y hy hr =>
        KCtx.Projectable.bind hr hdK' _ _ _ _,
      fun n y hh he => by rw [he] at hp; exact hp.elim,
      fun w info u as hh he => by rw [he] at hp; exact hp.elim,
      fun h => absurd h hp.not_persistent,
      ?_
    ⟩
    · simp [KCtx.bind, KCtx.set_apply, Ne.symm hne, hbK]
    refine Code.ImpureTypedInv.mono hb (Sigs.SameTypes.refl Sg) _ hk
      (Z := fun _ => False)
      (fun x => ?_)
      (JPreCtx.Le.refl JK)
      (fun x h => (hdp.nextExcl _ _ _ h).elim)
      fun _ h => False.elim h
    · by_cases hx : x = d.fvarId
      · subst hx
        refine ⟨fun h => by simp [KCtx.bind, KCtx.set_apply] at h, fun i' h' => ?_, fun _ _ h => ?_⟩
        · simp only [KCtx.bind, KCtx.set_apply, ↓ reduceIte, hne, Option.some.injEq] at h' ⊢
          exact ⟨_, rfl, by subst h'; exact ⟨rfl, .inl rfl⟩⟩
        · simp [KCtx.bind, KCtx.set_apply, hne] at h
      · by_cases hxb : x = b.fvarId
        · subst hxb
          refine ⟨
            fun h => by simp [KCtx.bind, KCtx.set_apply, hx] at h,
            fun i' h' => ?_,
            fun _ _ h => ?_
          ⟩
          · simp only [KCtx.bind, KCtx.set_apply, ↓ reduceIte, hx, Option.some.injEq] at h' ⊢
            exact ⟨_, rfl, by subst h'; exact ⟨rfl, .inl rfl⟩⟩
          · simp [KCtx.bind, KCtx.set_apply] at h
        · simp only [KCtx.bind, KCtx.set_apply, hx, hxb, ↓ reduceIte]
          exact KCtx.Le.refl (fun _ => False) K x

theorem sinkAlts_hasLet {p : LetValue .impure → Prop}
    : ∀ {alts alts' : List (Alt .impure)},
      AltsRel (fun _ => SinkRel b) alts alts' → Alts.HasLet p alts' → p b.value ∨ Alts.HasLet p alts
  | [], [], _, h => h.elim
  | .ctorAlt _ k _ :: alts, .ctorAlt _ k' _ :: alts', hr, h
  | .default k :: alts, .default k' :: alts', hr, h => by
    simp only [AltsRel, AltRel] at hr
    simp only [Alts.HasLet] at h ⊢
    have hk : SinkRel b k k' := by first | exact hr.1.2 | exact hr.1
    rcases h with h | h
    · rcases hk with rfl | ⟨rfl, -⟩
      · simp only [Code.HasLet] at h
        exact h.imp_right .inl
      · exact .inr (.inl h)
    · exact (sinkAlts_hasLet hr.2 h).imp_right .inr
  | [], _ :: _, hr, _
  | _ :: _, [], hr, _ => by
    simp [AltsRel] at hr
  | .ctorAlt .. :: _, .default .. :: _, hr, _
  | .default .. :: _, .ctorAlt .. :: _, hr, _ => by
    simp [AltsRel, AltRel] at hr
  | .alt .. :: _, _ :: _, hr, _ => by rename_i a _ _; cases a <;> simp [AltsRel, AltRel] at hr
  | _ :: _, .alt .. :: _, hr, _ => by rename_i a _ _ _; cases a <;> simp [AltsRel, AltRel] at hr

theorem sink_hasLet
    {p : LetValue .impure → Prop} {cs : Cases .impure} {alts' : Array (Alt .impure)}
    (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : ∀ (L : List (CodeDecl .impure)),
      SinkPast b L → Code.HasLet p (L.foldr attachCodeDecl (.cases (cs.updateAlts alts')))
        → p b.value ∨ Code.HasLet p (L.foldr attachCodeDecl (.cases cs))
  | [], _, h => by
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rcases alts' with ⟨alts'⟩
    simp only [Cases.alts] at halts
    simp only [List.foldr_nil, Cases.updateAlts, Code.HasLet] at h ⊢
    exact sinkAlts_hasLet halts h
  | e :: L, hL, h => by
    obtain ⟨d, rfl, -⟩ := hL e List.mem_cons_self
    simp only [List.foldr_cons, attachCodeDecl, Code.HasLet] at h ⊢
    rcases h with h | h
    · exact .inr (.inl h)
    · exact (sink_hasLet halts L (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) h).imp_right
        .inr

theorem IRefines.sink
    (hp : IsProj b.value)
    {cs : Cases .impure} {alts' : Array (Alt .impure)} {L : List (CodeDecl .impure)}
    (hL : SinkPast b L) (hP : ∀ d, CodeDecl.let d ∈ L → IsProj d.value) (hd : cs.discr ≠ b.fvarId)
    (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : IRefines (.let b (L.foldr attachCodeDecl (.cases cs)))
      (L.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) := by
  refine
    ⟨fun _ st Sg R retTy JK K E hb h => sink_typed hb hp hd halts L hL hP JK K E h, fun p hl => ?_⟩
  simp only [Code.HasLet]
  exact sink_hasLet halts L hL hl

end Sink

/-- `IRefines` is transitive only along `Preserves`, so the two are established together. -/
theorem IRefines.pushClosed : PushClosed fun S T => Preserves S T ∧ IRefines S T where
  refl c := ⟨.refl c, .refl c⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₁.1 h₂.2⟩
  attach d _ _ h := ⟨h.1.attach d, h.2.attach d⟩
  jpBody h := ⟨Preserves.jpBody h.1, IRefines.jpBody h.2⟩
  cases h := ⟨Preserves.cases (h.imp fun _ _ _ h => h.1), IRefines.cases (h.imp fun _ _ _ h => h.2)⟩
  sink hb hK hP hd halts := ⟨Preserves.sink hb hK hd halts, IRefines.sink hb hK hP hd halts⟩

theorem Code.pushProj_irefines {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : IRefines c (PushProjSpec.Code.pushProj c) :=
  (Code.pushProj_rel IRefines.pushClosed hyg tc).2

/-- The pure projection pushing keeps the typing before `inferBorrow`. -/
theorem Decl.pushProj_impureTypedInv
    {st : ImpureStage} (hb : st.borrows = false)
    {S : Sigs} {decl : Decl .impure} (hwf : Decl.WF decl) (htc : Decl.TypesClosed decl)
    (hpre : Decl.PreRC decl) (h : Decl.ImpureTypedInv st S decl)
    : Decl.ImpureTypedInv st S (PushProjSpec.Decl.pushProj decl) := by
  obtain ⟨hps, hv⟩ := h
  refine ⟨by simpa using hps, ?_⟩
  rcases hd : decl.value with c | e
  · simp only [hd] at hv
    have hpre : Code.PreRC c := by simpa [Code.PreRC, hd] using Decl.preRC_iff.1 hpre
    simp only [Decl.value_pushProj_code hd]
    have hr := Code.pushProj_irefines (hwf.hygienic hd) (htc.code hd)
    have := hr.typed hpre st S _ _ _ _ _ hb hv.1
    exact ⟨
      Code.ImpureTypedInv.mono hb (Sigs.SameTypes.refl S) _ this (KCtx.Le.refl (fun _ => False) _)
        (JPreCtx.Le.refl _)
        (fun _ => id)
        fun _ h => False.elim h,
      hv.2.of_hasLet hr.hasLet
    ⟩
  · simp only [Decl.value_pushProj_extern hd]

end Lean.Compiler.LCNF.PushProjSpec.Refine

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine

theorem Decl.preRC_pushProj
    {d : Decl .impure} (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hp : Decl.PreRC d)
    : Decl.PreRC (PushProjSpec.Decl.pushProj d) := by
  rw [Decl.preRC_iff] at hp ⊢
  rcases hv : d.value with c | e
  · rw [hv] at hp
    rw [Decl.value_pushProj_code hv]
    exact (Code.pushProj_preserves (hwf.hygienic hv) (htc.code hv)).preRC hp
  · rw [Decl.value_pushProj_extern hv]; trivial

/-- An output of `pushProj` is typed before `inferBorrow` if its input is. -/
theorem Rel.impureTypedInv
    {st : ImpureStage} (hb : st.borrows = false)
    {S : Sigs} {d d' : Decl .impure} (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hr : Rel d d')
    (hp : Decl.PreRC d) (h : Decl.ImpureTypedInv st S d)
    : Decl.ImpureTypedInv st S d' := by
  have hnd : (d.params.toList.map (·.fvarId)).Nodup := by
    have hu := hwf.uniqueBinders
    unfold Decl.UniqueBinders at hu
    split at hu
    · exact (List.nodup_append.1 hu).1
    · exact hu
  exact Decl.ImpureTypedInv.rename hb hr hnd (Decl.pushProj_invariants hwf htc).2.1
    (Decl.preRC_pushProj hwf htc hp) (Decl.pushProj_impureTypedInv hb hwf htc hp h)

/-- The outputs of `pushProj` are typed before `inferBorrow` if its inputs are. -/
theorem pushProj_impureTypedInv
    {occurrence : Nat} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} {st : ImpureStage} (hb : st.borrows = false)
    {S : Sigs}
    (h : (pushProj occurrence).run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (htc : ∀ decl ∈ decls, Decl.TypesClosed decl) (hp : ∀ decl ∈ decls, Decl.PreRC decl)
    (ht : ∀ decl ∈ decls, Decl.ImpureTypedInv st S decl)
    : ∀ decl ∈ decls', Decl.ImpureTypedInv st S decl := by
  intro d' hd'
  obtain ⟨d, hd, hr⟩ := (pushProj_run_rel h hwf htc).exists_of_mem_array hd'
  exact hr.impureTypedInv hb (hwf.decls d hd) (htc d hd) (hp d hd) (ht d hd)

end Lean.Compiler.LCNF.PushProjSpec
