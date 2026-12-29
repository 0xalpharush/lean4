module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.CallFrame
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Simulation of calls of functions and of reads of constants. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ₁ Γ'' : RcCtx} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv} {x : FVarId} {ty : Expr} {t : Impure.Trace} {Kp : Impure.Post} {K : Heap.Post}

/-- What holds before a call with arguments `as` for parameters `ps`. -/
structure CallPre
    (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (σ₀ σ : Heap.State) (R : List Heap.Val) (E : List Addr) (Γ Γ₁ Γ₂ : RcCtx) (ρp : Impure.ValEnv)
    (ρh : Heap.ValEnv) (x : FVarId) (ps : List (Param .impure)) (as : List (Arg .impure))
    (pvs : List Impure.Val) (vs : List Heap.Val) (xs : List FVarId)
    : Prop where
  hc : Covers Γ₂ xs
  hxs : x ∉ xs
  frame : FrameOk S σ (Footprint σ₀ R) Γ₂ ρp ρh E
  weak₁ : Weak Γ₁ Γ₂
  weak : Weak Γ Γ₂
  noExcl : ∀ y j, Γ₂ y = some j → ¬j.IsExcl
  argsOk : ArgsOk σ (E ++ frameHandles Γ₂ ρh xs) ps pvs vs
  heap : HeapOk S σ (E ++ frameHandles Γ₂ ρh xs ++ ownedArgs ps vs)
  reach : ∀ v ∈ relevantArgs ps vs, ∀ b, σ.Reaches v b → Footprint σ₀ R b ∨ σ.Persistent b
  tok
    : ∀ v ∈ relevantArgs ps vs, ∀ z j t,
      Γ₂ z = some j → j.mode = .token → ρh z = some (.ptr t) → ¬ σ.Reaches v t
  rel : ArgsRel (ArgFacts σ (Footprint σ₀ R) Γ ρp ρh E) as pvs vs
  prot
    : ∀ w j a,
      Γ₁ w = some j → j.mode ≠ .nonref → j.mode ≠ .token → ρh w = some (.ptr a)
        → σ.Prot (E ++ frameHandles Γ₂ ρh xs) a

variable {Δp : Impure.Env} {f : Name} {rt : Expr}

theorem call_pre
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none)
    {ps : List (Param .impure)} {as : List (Arg .impure)} (hlen : ps.length = as.length)
    (hfit : ArgsFit Γ ps as) (hcons : Γ.consumeArgsWith ps as = some Γ₁)
    (hwf₁ : Γ₁.PtrWF ρh) (hbl : BorrowArgsLive Γ₁ ps as)
    {ib : VarInfo} (hd : (Γ₁.unexcl.set x (some ib)).DropsTo Γ'')
    (hwf : Γ''.WF)
    {pvs : List Impure.Val} (htys : Impure.Val.HasTys ps pvs) (hpv : as.mapM ρp.evalArg = some pvs)
    : ∃ vs xs,
      as.mapM ρh.evalArg = some vs
        ∧ CallPre S consts G Init σ₀ σ R E Γ Γ₁ (Γ''.set x none) ρp ρh x ps as pvs vs xs := by
  obtain ⟨xs, hc, hdom⟩ := hinv.frame.covers
  have hxs : x ∉ xs := fun h => by have := (hdom x).2 h; simp [hxΓ] at this
  obtain ⟨vs, hvs, hrel⟩ := evalArgs_facts hinv.frame (consumeArgsWith_live hcons hbl hlen) hpv
  obtain ⟨hokc, hW₁⟩ :=
    consumeArgsWith_heap hcons hinv.frame.valsOk hvs hc (M := [])
      (by simpa using hinv.frame.heap_of_covers hc)
  have hF₁ := hinv.frame.weakP hW₁ hwf₁
  have hWu : Weak Γ Γ₁.unexcl := hW₁.trans Γ₁.weak_unexcl
  obtain ⟨hW₂, hF₂, hfh₂⟩ := let_prep hinv.frame hxΓ hWu hd hwf
  have hfh : frameHandles (Γ''.set x none) ρh xs = frameHandles Γ₁ ρh xs := by
    rw [hfh₂ xs hxs, RcCtx.unexcl_frameHandles]
  have hc₁ := hW₁.covers hc
  have hok₀ := hinv.frame.heap_of_covers hc
  have hprot
      : ∀ w j a,
        Γ₁ w = some j → j.mode ≠ .nonref → j.mode ≠ .token → ρh w = some (.ptr a)
          → σ.Prot (E ++ frameHandles (Γ''.set x none) ρh xs) a := fun w j a hj hn _ ha => by
    rw [hfh]; exact hF₁.prot hc₁ hj hn ha
  refine ⟨
    vs,
    xs,
    hvs,
    ⟨
      hW₂.covers hc,
      hxs,
      hF₂,
      Weak.trans Γ₁.weak_unexcl (let_weak₁ hd),
      hW₂,
      fun y j hy =>
        (Weak.trans Γ₁.weak_unexcl (let_weak₁ hd)
          |> fun _ => (let_weak₁ hd).not_excl (fun z k hz => RcCtx.unexcl_not_excl hz) hy),
      ?_,
      ?_,
      ?_,
      ?_,
      hrel,
      hprot
    ⟩
  ⟩
  · refine argsOk_of hW₁ (fun w j a hj hl hig ha => ?_) htys hrel hfit hbl hlen
    by_cases hn : j.mode = .nonref
    · obtain ⟨pv, hv, hf⟩ := hF₁.facts hj hl
      have := hf.mode
      rw [hn] at this
      rw [hf.hh] at ha
      cases ha
      exact absurd rfl ((this) a)
    · exact hprot w j a hj hn (fun h => by unfold VarInfo.IsLive at hl; rw [h] at hl; exact hl) ha
  · rw [hfh]; simpa using hokc
  · intro v hv b hr
    rcases relevant_facts hrel v hv with rfl | ⟨w, j, pv, -, hj, hig, hf⟩
    · obtain ⟨_, h⟩ := hr.isPtr; cases h
    · obtain ⟨c, rfl⟩ := hr.isPtr
      exact hinv.foot.reaches hok₀ ((hf.fp) c rfl) hr
  · intro v hv z j t hz hm hzt hr
    rcases relevant_facts hrel v hv with rfl | ⟨w, j', pv, -, hj', hig, hf⟩
    · obtain ⟨_, h⟩ := hr.isPtr; cases h
    · obtain ⟨c, rfl⟩ := hr.isPtr
      obtain ⟨j₀, hj₀, -, -, hle⟩ := hW₂ z j hz
      have hm₀ : j₀.mode = .token := by grind
      obtain ⟨⟨d, htd⟩, hth⟩ := hinv.frame.excl_obj hj₀ (.inr hm₀) hzt
      have hwz : w ≠ z := by rintro rfl; rw [hj₀] at hj'; cases hj'; exact hf.not_token hm₀
      have hct : c ≠ t := by
        rintro rfl; exact hinv.frame.noAlias z j₀ c hj₀ (.inr hm₀) hzt w j' hwz hj' hig hf.hh
      have hn : j'.mode ≠ .nonref := fun hn => by
        have := hf.mode; rw [hn] at this; exact (this) c rfl
      exact hok₀.unreached (List.mem_append_right _ (mem_frameHandles (hc.2 z (by simp [hj₀])) hth))
        htd (hinv.frame.prot hc hj' hn hf.hh) hct hr

/--
Shared call setup for `sim_fap` and `sim_fapDerived`: builds the `CallPre` invariant and reduces
`Heap.LetValue.wp` for a non-nullary `.fap` to handling the `ResultOk` postcondition.
-/
private theorem sim_fap_core
    {as : Array (Arg .impure)} {h} {ps : Array (Param .impure)} {ib : VarInfo}
    (hcs : ∀ c, consts c → S.params c = some #[]) (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hxΓ : Γ x = none) (hne : as ≠ #[]) (hps : S.params f = some ps)
    (hlen : ps.size = as.size) (hfit : ArgsFit Γ ps.toList as.toList)
    (hcons : Γ.consumeArgsWith ps.toList as.toList = some Γ₁) (hwf₁ : Γ₁.WF)
    (hbl : BorrowArgsLive Γ₁ ps.toList as.toList)
    (hd : (Γ₁.unexcl.set x (some ib)).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.fap f as h) t Kp)
    (hres : ∀ pvs vs xs (P' : Impure.Post),
      (∀ t' r, P' t' r → (∀ rt, S.ret f = some rt → r.HasTy rt) → Kp (t ++ t') r)
        → CallPre S consts G Init σ₀ σ R E Γ Γ₁ (Γ''.set x none) ρp ρh x ps.toList as.toList pvs vs
          xs
        → S.relevantArgs f vs = relevantArgs ps.toList vs
        → ∀ t' r σ',
          ResultOk S consts G Init f vs (E ++ frameHandles (Γ''.set x none) ρh xs) (P' t') σ r σ'
            → K (t ++ t') r σ')
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty (.fap f as h) t σ K := by
  simp only [Impure.LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hwp
  obtain ⟨pvs, hpv, htys, P', hΔ, hP'⟩ := hwp
  obtain ⟨vs, xs, hvs, pre⟩ :=
    call_pre hinv hxΓ (by simpa using hlen) hfit hcons (hwf₁.ptrWF ρh) hbl hd hwf (htys ps hps) hpv
  have hvlen : vs.length = as.size := by have := pre.rel.length; simpa using this.2
  have hvne : vs ≠ [] := fun h =>
    hne (by rw [h] at hvlen; exact Array.eq_empty_of_size_eq_zero hvlen.symm)
  have hev : ρh.evalArgs as = some vs := hvs
  simp only [Heap.LetValue.wp, hev, Option.Holds_bind, Option.some.injEq, exists_eq_left']
  have hnc : ¬ consts f := fun hc => by
    rw [hcs f hc] at hps
    cases hps
    exact hne (Array.eq_empty_of_size_eq_zero (by simpa using hlen.symm))
  have hrel : S.relevantArgs f vs = relevantArgs ps.toList vs := by simp [Sigs.relevantArgs, hps]
  have hcall : Heap.Call S (Heap.ofImpure S consts G Init Δp) f vs t σ K :=
    ⟨
      fun ps' hps' => by
        rw [hps] at hps'; cases hps'; exact Heap.Val.hasTys_of_argsOk (htys ps hps) pre.argsOk,
      fun t' => ResultOk S consts G Init f vs (E ++ frameHandles (Γ''.set x none) ρh xs) (P' t') σ,
      ⟨hnc, ps, pvs, P', _, hps, hΔ, htys ps hps, pre.argsOk, pre.heap, hinv.glob, fun _ _ _ h => h⟩,
      fun t' r σ' hr _ => hres pvs vs xs P' hP' pre hrel t' r σ' hr
    ⟩
  match vs, hvne, hcall with
  | _ :: _, _, hcall => exact hcall

/-- `let x := f as` for a function `f` that does not return a derived value. -/
theorem sim_fap
    {as : Array (Arg .impure)} {h} {ps : Array (Param .impure)}
    (hcs : ∀ c, consts c → S.params c = some #[]) (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hxΓ : Γ x = none) (hne : as ≠ #[]) (hder : borrowedDerived f = none)
    (hps : S.params f = some ps) (hrt : S.ret f = some rt) (hk : IsObjTy rt ↔ IsObjTy ty)
    (hlen : ps.size = as.size) (hfit : ArgsFit Γ ps.toList as.toList)
    (hcons : Γ.consumeArgsWith ps.toList as.toList = some Γ₁) (hwf₁ : Γ₁.WF)
    (hbl : BorrowArgsLive Γ₁ ps.toList as.toList)
    (hd : (Γ₁.unexcl.bind x ty (.obj 1 false none)).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.fap f as h) t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty (.fap f as h) t σ K := by
  rw [RcCtx.bind_eq] at hd
  refine sim_fap_core hcs hinv hxΓ hne hps hlen hfit hcons hwf₁ hbl hd hwf hwp
    fun pvs vs xs P' hP' pre hrel t' r σ' hr => ?_
  obtain ⟨hpres, hfoot, hglob', rt', pr, hrt', hkind, hpr, hprty, hrep, hfpr, hheap⟩ := hr
  rw [hrt] at hrt'
  cases hrt'
  rw [hder] at hheap
  replace hheap := hheap.1
  rw [hrel] at hfoot hfpr
  obtain ⟨hF', hfoot', hpres'⟩ :=
    call_post pre.frame pre.hc pre.noExcl hinv.foot hinv.pres hpres hfoot hheap.of_append
      pre.reach pre.tok
  have hKpr := hP' t' pr hpr fun _ h => by rw [hrt] at h; cases h; exact hprty
  have hty := hKp _ pr hKpr
  have hhty := Heap.Val.hasTy_of_valRep hty (hkind.kindOk.trans hk) hrep
  have hrpr : ∀ a, r = .ptr a → rt.isPossibleRef = true := fun a ha => by
    subst ha; exact hkind.possibleRef_of_ptr
  refine hK _ pr r σ' hKpr hhty (FieldsKept.of_preserve pre.frame pre.hc hpres) ⟨
    let_finish hF' pre.hc pre.hxs hd hwf ?_ ?_ (fun _ _ _ h => by split at h <;> cases h) ?_ ?_,
    hfoot',
    hglob',
    hpres'
  ⟩
  · by_cases hpr : ty.isPossibleRef = true
    · cases r with
      | ptr a =>
        have := hrpr a rfl
        simpa [infoHandles, hpr, this, Heap.Val.addrs] using hheap
      | _ => simpa [infoHandles, hpr] using hheap.of_append
    · simpa [infoHandles, hpr] using hheap.of_append
  · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hty hhty
      (fun _ h => by cases h)
      (fun a ha => ?_)
      fun _ => ⟨(fun _ => by omega), (fun h => by cases h), fun _ _ h => by cases h⟩
    rcases hfpr a ha with (⟨v, hv, hr⟩ | hn) | hp
    · rcases pre.reach v hv a hr with h | h
      · exact .inl h
      · obtain ⟨d, hd'⟩ := h; exact .inr ⟨d, hpres.2.1 a d hd'⟩
    · exact .inl (hinv.foot.fresh hn)
    · exact .inr hp
  · grind [VarInfo.IsExcl]
  · intro hity a ha z j hz hex hza
    rcases hex with hex | hm
    · exact pre.noExcl z j hz hex
    · obtain ⟨⟨d, had⟩, hah⟩ := hF'.excl_obj hz (.inr hm) hza
      rw [ha] at hheap
      simp only [Heap.Val.addrs] at hheap
      exact hheap.not_mem had
        (List.mem_append_right E (mem_frameHandles (pre.hc.2 z (by simp [hz])) hah))

/-- `let x := f as` for a function `f` that returns a value derived from its arguments. -/
theorem sim_fapDerived
    {as : Array (Arg .impure)} {h} {ps : Array (Param .impure)} {idxs : List Nat} {qs : List FVarId}
    (hcs : ∀ c, consts c → S.params c = some #[]) (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hxΓ : Γ x = none) (hne : as ≠ #[]) (hder : borrowedDerived f = some idxs)
    (hps : S.params f = some ps) (hrt : S.ret f = some rt) (hk : IsObjTy rt ↔ IsObjTy ty)
    (hlen : ps.size = as.size) (hfit : ArgsFit Γ ps.toList as.toList)
    (hcons : Γ.consumeArgsWith ps.toList as.toList = some Γ₁) (hwf₁ : Γ₁.WF)
    (hbl : BorrowArgsLive Γ₁ ps.toList as.toList)
    (hq₁ : ∀ q ∈ qs, ∃ i ∈ idxs, as[i]? = some (.fvar q) ∧ ∃ j, Γ₁ q = some j ∧ j.IsRef)
    (hq₂
      : ∀ i ∈ idxs, ∀ q, as[i]? = some (.fvar q) → q ∈ qs ∨ ∃ j, Γ₁ q = some j ∧ j.mode = .nonref)
    (hd : (Γ₁.unexcl.bind x ty (.obj 0 false (some qs))).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.fap f as h) t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty (.fap f as h) t σ K := by
  rw [RcCtx.bind_eq] at hd
  have hW₁ : Weak Γ Γ₁ := consumeArgsWith_weak hcons
  have hqx : ∀ q ∈ qs, q ≠ x := fun q hq => by
    obtain ⟨-, -, -, j, hj, -⟩ := hq₁ q hq
    obtain ⟨j₀, hj₀, -⟩ := hW₁ q j hj
    rintro rfl
    rw [hxΓ] at hj₀
    cases hj₀
  refine sim_fap_core hcs hinv hxΓ hne hps hlen hfit hcons hwf₁ hbl hd hwf hwp
    fun pvs vs xs P' hP' pre hrel t' r σ' hr => ?_
  obtain ⟨hpres, hfoot, hglob', rt', pr, hrt', hkind, hpr, hprty, hrep, -, hheap⟩ := hr
  rw [hrt] at hrt'
  cases hrt'
  rw [hder] at hheap
  obtain ⟨hheap, hderiv⟩ := hheap
  rw [hrel] at hfoot
  obtain ⟨hF', hfoot', hpres'⟩ :=
    call_post pre.frame pre.hc pre.noExcl hinv.foot hinv.pres hpres hfoot hheap pre.reach pre.tok
  have hKpr := hP' t' pr hpr fun _ h => by rw [hrt] at h; cases h; exact hprty
  have hty := hKp _ pr hKpr
  have hsrc
      : ∀ a,
        r = .ptr a
          → σ'.Persistent a
            ∨ ∃ q ∈ qs, ∃ b,
              ρh q = some (.ptr b) ∧ σ'.Reaches (.ptr b) a ∧ (Footprint σ₀ R b ∨ σ.Persistent b)
                ∧ σ.Prot (E ++ frameHandles (Γ''.set x none) ρh xs) b
                ∧ ∀ z jz, Γ z = some jz → jz.mode = .token → ρh z ≠ some (.ptr b) := by
    intro a ha
    rcases hderiv a ha with hp | ⟨i, hi, b, hvb, hrb⟩
    · exact .inl hp
    · obtain ⟨arg, p, harg, hfa⟩ := pre.rel.get hvb
      cases arg with
      | erased => obtain ⟨-, h⟩ := hfa.1 rfl; cases h
      | fvar q =>
        obtain ⟨jq, hjq, hfq⟩ := hfa.2 q rfl
        have harg' : as[i]? = some (.fvar q) := by simpa using harg
        rcases hq₂ i hi q harg' with hq | ⟨j, hj, hjm⟩
        · obtain ⟨-, -, -, j, hj, hjr⟩ := hq₁ q hq
          obtain ⟨j₀, hj₀, hty₀, -⟩ := hW₁ q j hj
          rw [hjq] at hj₀
          cases hj₀
          have hjn : j.mode ≠ .nonref := fun hn => by
            unfold VarInfo.IsRef at hjr; rw [hn] at hjr; exact hjr
          have hjt : j.mode ≠ .token := fun hn => by
            unfold VarInfo.IsRef at hjr; rw [hn] at hjr; exact hjr
          have hig₀ : ¬ IsIgnoredTy jq.ty := fun hi' => by
            have hn := hfq.ign hi'
            obtain ⟨j₀', hj₀', -, -, hle⟩ := hW₁ q j hj
            rw [hjq] at hj₀'
            cases hj₀'
            have hpr := hi'.not_possibleRef
            rcases jq with ⟨m₀, _, _⟩
            rcases j with ⟨m', _, _⟩
            simp only at hn hle hjn hjt hpr
            subst hn
            cases m' <;> simp_all
          refine .inr ⟨
            q,
            hq,
            b,
            hfq.hh,
            hrb,
            (hfq.fp) b rfl,
            pre.prot q j b hj hjn hjt hfq.hh,
            fun z jz hz hzt hzb => ?_
          ⟩
          have hqz : q ≠ z := by rintro rfl; rw [hjq] at hz; cases hz; exact hfq.not_token hzt
          exact hinv.frame.noAlias z jz b hz (.inr hzt) hzb q jq hqz hjq hig₀ hfq.hh
        · obtain ⟨j₀, hj₀, hty₀, -, hle⟩ := hW₁ q j hj
          rw [hjq] at hj₀
          cases hj₀
          have hn₀ : jq.mode = .nonref := by grind
          have := hfq.mode
          rw [hn₀] at this
          exact absurd rfl ((this) b)
      | type _ h => nomatch h
  have hhty := Heap.Val.hasTy_of_valRep hty (hkind.kindOk.trans hk) hrep
  refine hK _ pr r σ' hKpr hhty
    (FieldsKept.of_preserve pre.frame pre.hc hpres)
    ⟨let_finish hF' pre.hc pre.hxs hd hwf ?_ ?_ ?_ ?_ ?_, hfoot', hglob', hpres'⟩
  · by_cases hpr : ty.isPossibleRef = true <;> cases r <;> simp [infoHandles, hpr] <;> exact hheap
  · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hty hhty
      (fun _ h => by cases h)
      (fun a ha => ?_)
      fun _ => ?_
    · rcases hsrc a ha with hp | ⟨q, hq, b, hqb, hrb, hfb, -, -⟩
      · exact .inr hp
      · refine hfoot'.reaches hheap (hfb.imp_right fun ⟨d, hd'⟩ => ⟨d, hpres.2.1 b d hd'⟩) hrb
    · refine ⟨(fun h => by cases h), (fun h => by cases h), fun ps' a hps' ha => ?_⟩
      cases hps'
      rcases hsrc a ha with hp | ⟨q, hq, b, hqb, hrb, -, -, -⟩
      · exact .inl (.inl hp)
      · exact .inr ⟨q, hq, b, by rw [Heap.ValEnv.set_ne _ _ (hqx q hq)]; exact hqb, hrb⟩
  · grind
  · grind [VarInfo.IsExcl]
  · intro hity a ha z j hz hex hza
    rcases hex with hex | hm
    · exact pre.noExcl z j hz hex
    · obtain ⟨⟨d, had⟩, hah⟩ := hF'.excl_obj hz (.inr hm) hza
      have hamem : a ∈ E ++ frameHandles (Γ''.set x none) ρh xs :=
        List.mem_append_right _ (mem_frameHandles (pre.hc.2 z (by simp [hz])) hah)
      rcases hsrc a ha with hp | ⟨q, hq, b, hqb, hrb, -, hpb, hnt⟩
      · exact hp.ne_rc_pos had (by simp)
      · obtain ⟨j₀, hj₀, -, -, hle⟩ := pre.weak z j hz
        have hm₀ : j₀.mode = .token := by grind
        have hba : b ≠ a := by rintro rfl; exact hnt z j₀ hj₀ hm₀ hza
        exact hheap.unreached hamem had (hpb.preserve hpres) hba hrb

/-- `let x := c` for an argument-less call: the value of a constant, or a call. -/
theorem sim_const
    {h}
    (hG : Δp.AdmitsConsts consts G) (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hxΓ : Γ x = none) (hnull : NullaryOk S consts Init f) (hrt : S.ret f = some rt)
    (hk : IsObjTy rt ↔ IsObjTy ty) (hd : (Γ.unexcl.bind x ty .persistent).DropsTo Γ'')
    (hwf : Γ''.WF) (hwp : Impure.LetValue.wp S Δp ρp ty (.fap f #[] h) t Kp)
    (hKp : ∀ t r, Kp t r → r.HasTy ty) (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty (.fap f #[] h) t σ K := by
  simp only [Impure.LetValue.wp, Impure.ValEnv.evalArgs, List.mapM_nil, Option.pure_def,
      Option.Holds_bind, Option.some.injEq, exists_eq_left']
    at hwp
  obtain ⟨-, P', hΔ, hP'⟩ := hwp
  simp only [Heap.LetValue.wp, Heap.ValEnv.evalArgs, List.mapM_nil, Option.pure_def]
  rw [RcCtx.bind_eq] at hd
  have hmode
      : ∀ v : Heap.Val,
        (∀ a, v = .ptr a → σ.Persistent a) → ty.isPossibleRef = true
          → ModeOk σ ρh E v .persistent := fun v hv _ =>
    hv
  cases hgf : σ.globals f with
  | some v =>
    obtain ⟨hcf, hpv, rt', pv, hrt', hkv, hGpv, hpvty, hrep⟩ := hinv.glob.2 f v hgf
    rw [hrt] at hrt'
    cases hrt'
    have hKpv : Kp t pv := by
      have := hP' [] pv (hG f t P' hcf hΔ pv hGpv) fun _ h => by rw [hrt] at h; cases h; exact hpvty
      rwa [List.append_nil] at this
    have hhty := Heap.Val.hasTy_of_valRep (hKp _ _ hKpv) (hkv.kindOk.trans hk) hrep
    refine hK _ _ _ _ hKpv hhty (FieldsKept.refl _ _ _)
      (let_pure hinv hxΓ Γ.weak_unexcl (RcCtx.unexcl_frameHandles Γ ρh) hd hwf
        (VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep (hKp _ _ hKpv)
          hhty
          (fun _ h => by cases h)
          (fun a ha => .inr (hpv a ha))
          (fun hpr => hmode v hpv hpr))
        ?_ ?_ ?_)
    · intro a ha
      exfalso
      by_cases hpr : ty.isPossibleRef = true <;> cases v <;> simp [infoHandles, hpr] at ha
    · intro n e ps hm; by_cases hpr : ty.isPossibleRef = true <;> simp [hpr] at hm
    · refine ⟨fun hex => ?_, fun _ a ha z j hz hex hza => ?_⟩
      · exfalso; by_cases hpr : ty.isPossibleRef = true <;> simp [VarInfo.IsExcl, hpr] at hex
      · obtain ⟨⟨d, had⟩, -⟩ := hinv.frame.excl_obj hz hex hza
        exact (hpv a ha).ne_rc_pos had (by simp)
  | none =>
    have hnc : ¬ consts f ∧ S.params f = some #[] := by
      rcases hnull with hi | h'
      · have := hinv.glob.1 f hi; rw [hgf] at this; cases this
      · exact h'
    obtain ⟨vs, xs, hvs, pre⟩ :=
      call_pre (ps := []) (as := []) hinv hxΓ rfl trivial rfl hinv.frame.wf trivial hd hwf
        (pvs := []) trivial rfl
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
    subst hvs
    have hrel : S.relevantArgs f [] = relevantArgs [] [] := by simp [Sigs.relevantArgs, hnc.2]
    refine ⟨
      fun ps' hps' => by rw [hnc.2] at hps'; cases hps'; trivial,
      fun t' => ResultOk S consts G Init f [] (E ++ frameHandles (Γ''.set x none) ρh xs) (P' t') σ,
      ⟨
        hnc.1,
        #[],
        [],
        P',
        _,
        hnc.2,
        hΔ,
        trivial,
        pre.argsOk,
        pre.heap,
        hinv.glob,
        fun _ _ _ h => h
      ⟩,
      fun t' r σ' hr _ => ?_
    ⟩
    obtain ⟨hpres, hfoot, hglob', rt', pr, hrt', hkind, hpr, hprty, hrep, -, hheap⟩ := hr
    rw [hrt] at hrt'
    cases hrt'
    have hres
        : HeapOk S σ' (E ++ frameHandles (Γ''.set x none) ρh xs)
          ∧ ∀ a, r = .ptr a → σ'.Persistent a := by
      cases hder : borrowedDerived f with
      | none => rw [hder] at hheap; exact ⟨hheap.1.of_append, hheap.2 rfl⟩
      | some idxs =>
        rw [hder] at hheap
        exact
          ⟨hheap.1, fun a ha => (hheap.2 a ha).resolve_right fun ⟨_, _, _, h, _⟩ => by simp at h⟩
    rw [hrel] at hfoot
    obtain ⟨hF', hfoot', hpres'⟩ :=
      call_post pre.frame pre.hc pre.noExcl hinv.foot hinv.pres hpres hfoot hres.1 pre.reach pre.tok
    have hKpr := hP' t' pr hpr fun _ h => by rw [hrt] at h; cases h; exact hprty
    have hhty := Heap.Val.hasTy_of_valRep (hKp _ _ hKpr) (hkind.kindOk.trans hk) hrep
    refine hK _ pr r σ' hKpr hhty (FieldsKept.of_preserve pre.frame pre.hc hpres) ⟨
      let_finish hF' pre.hc pre.hxs hd hwf ?_ ?_ (fun _ _ _ h => by split at h <;> cases h) ?_ ?_,
      hfoot',
      hglob',
      hpres'
    ⟩
    · by_cases hpr : ty.isPossibleRef = true <;> cases r <;> simp [infoHandles, hpr]
        <;> exact hres.1
    · exact VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep
        (hKp _ _ hKpr) hhty
        (fun _ h => by cases h)
        (fun a ha => .inr (hres.2 a ha))
        fun _ => hres.2
    · intro hex
      exfalso
      by_cases hpr : ty.isPossibleRef = true <;> simp [VarInfo.IsExcl, hpr] at hex
    · intro _ a ha z j hz hex hza
      obtain ⟨⟨d, had⟩, -⟩ := hF'.excl_obj hz hex hza
      exact (hres.2 a ha).ne_rc_pos had (by simp)

end

end Lean.Compiler.LCNF.Sem
