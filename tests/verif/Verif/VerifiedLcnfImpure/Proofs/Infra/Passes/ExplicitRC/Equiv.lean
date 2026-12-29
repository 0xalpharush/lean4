module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.QSort
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.QSort
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.StateT
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.HashMap
public import Std.Data.HashSet.Lemmas
public import Std.Data.HashMap.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdMap
public import Verif.VerifiedLcnfImpure.Base.Axioms
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Lemmas
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.PhaseExt
import all Verif.VerifiedLcnfImpure.Base.LCtx
import all Lean.Compiler.LCNF.Basic

/-! `Code.explicitRc` computes `ExplicitRcModel.codeF`. -/

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ExplicitRcModel

open ImpureType

variable
  {α : Type} {x : RcM α} {epost : Exception → Prop} {post : Code .impure → RAssn}
  {s₀ : CompilerM.State} {ctx : Context} {st : State}

abbrev RAssn := Context → State → CompilerM.Context → CompilerM.State → Prop

theorem RcM.wp_apply
    (x : RcM α) (post : α → RAssn) (epost : Exception → Prop) (ctx : Context) (st : State)
    (c : CompilerM.Context) (s : CompilerM.State)
    : wp x post epost ctx st c s
      ↔ match x ctx st c s with
        | .ok ((a, st'), s') => post a ctx st' c s'
        | .error e => epost e := by
  rw [ReaderT.wp_apply_eq, StateTCompilerM.wp_apply]
  simp only [ReaderT.run]
  rcases x ctx st c s with e | ⟨⟨a, st'⟩, s'⟩ <;> exact Iff.rfl

theorem RcM.triple_iff {P : RAssn} {Q : α → RAssn} {E : Exception → Prop}
    : ⦃P⦄ x ⦃Q; E⦄
      ↔ ∀ ctx st c s,
        P ctx st c s
          → match x ctx st c s with
            | .ok ((a, st'), s') => Q a ctx st' c s'
            | .error e => E e := by
  rw [Triple.iff]
  exact forall_congr' fun ctx =>
    forall_congr' fun st =>
      forall_congr' fun c => forall_congr' fun s => imp_congr_right fun _ => RcM.wp_apply ..

theorem RcM.Triple.of_pre
    {P P' : RAssn} {Q : α → RAssn} {E : Exception → Prop}
    (h : ⦃P'⦄ x ⦃Q; E⦄) (hp : ∀ ctx st c s, P ctx st c s → P' ctx st c s)
    : ⦃P⦄ x ⦃Q; E⦄ :=
  ⟨fun ctx st c s h' => h.le_wp ctx st c s (hp ctx st c s h')⟩

theorem RcM.Triple.mono_post
    {P : RAssn} {Q Q' : α → RAssn} {E : Exception → Prop}
    (h : ⦃P⦄ x ⦃Q; E⦄) (hQ : ∀ a ctx st c s, Q a ctx st c s → Q' a ctx st c s)
    : ⦃P⦄ x ⦃Q'; E⦄ := by
  grind [RcM.triple_iff]

@[spec]
theorem useVar_spec (x : FVarId) (sb : FVarId → Bool) {post : Unit → RAssn}
    : ⦃fun ctx st c s => post () ctx ⟨useVarF ctx x sb st.liveVars⟩ c s⦄
      useVar x sb
      ⦃post; epost⦄ := by
  vcgen [useVar, isLive, modifyLive]
  all_goals simp_all (config := { zetaDelta := true }) [useVarF]

theorem list_forM_fold
    (l : List α) (f : α → RcM Unit) (g : Context → α → LiveVars → LiveVars)
    (hf : ∀ a ∈ l, ∀ (post : Unit → RAssn) (epost : Exception → Prop),
      ⦃fun ctx st c s => post () ctx ⟨g ctx a st.liveVars⟩ c s⦄ f a ⦃post; epost⦄)
    (post : Unit → RAssn) (epost : Exception → Prop)
    : ⦃fun ctx st c s => post () ctx ⟨l.foldl (fun L a => g ctx a L) st.liveVars⟩ c s⦄
      l.forM f
      ⦃post; epost⦄ := by
  induction l generalizing post with
  | nil => simp only [List.forM, List.foldl_nil]; vcgen; all_goals simp_all
  | cons a l ih =>
    have ha := hf a (by simp)
    have hl := ih (fun b hb => hf b (by simp [hb]))
    clear ih hf
    simp only [List.forM, List.foldl_cons]
    vcgen
    all_goals simp_all

theorem array_forM_fold
    (xs : Array α) (f : α → RcM Unit) (g : Context → α → LiveVars → LiveVars)
    (hf : ∀ a ∈ xs, ∀ (post : Unit → RAssn) (epost : Exception → Prop),
      ⦃fun ctx st c s => post () ctx ⟨g ctx a st.liveVars⟩ c s⦄ f a ⦃post; epost⦄)
    (post : Unit → RAssn) (epost : Exception → Prop)
    : ⦃fun ctx st c s => post () ctx ⟨xs.foldl (fun L a => g ctx a L) st.liveVars⟩ c s⦄
      xs.forM f
      ⦃post; epost⦄ := by
  rcases xs with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  simp only [← Array.foldl_toList]
  exact list_forM_fold l f g (fun a ha => hf a (by simpa using ha)) post epost

@[spec]
theorem useArgs_spec (args : Array (Arg .impure)) {post : Unit → RAssn}
    : ⦃fun ctx st c s => post () ctx ⟨useArgsF ctx args st.liveVars⟩ c s⦄
      useArgs args
      ⦃post; epost⦄ := by
  unfold useArgs
  refine array_forM_fold args _
    (fun ctx arg L =>
      match arg with
      | .fvar x => useVarF ctx x (argsSb args) L
      | .erased => L)
    (fun a _ post epost => ?_)
    post epost
  match a with
  | .fvar x => exact useVar_spec x _
  | .erased => vcgen; all_goals simp_all

@[spec]
theorem useLetValue_spec
    (v : LetValue .impure) (hv : ∀ y h, v ≠ .isShared y h) {post : Unit → RAssn}
    : ⦃fun ctx st c s => post () ctx ⟨useLetValueF ctx v st.liveVars⟩ c s⦄
      useLetValue v
      ⦃post; epost⦄ := by
  unfold useLetValue
  split
  all_goals first | (exfalso; exact hv _ _ rfl) | (vcgen; all_goals simp_all [useLetValueF])

@[spec]
theorem bindVar_spec (x : FVarId) {post : Unit → RAssn}
    : ⦃fun ctx st c s => post () ctx ⟨st.liveVars.erase x⟩ c s⦄ bindVar x ⦃post; epost⦄ := by
  vcgen [bindVar, modifyLive]
  all_goals exact ‹_›

@[spec]
theorem addBorrows_spec (L : LiveVars) {post : LiveVars → RAssn}
    : ⦃fun ctx st c s => post (addBorrowsF ctx L) ctx st c s⦄ addBorrows L ⦃post; epost⦄ := by
  vcgen [addBorrows]
  all_goals simp_all (config := { zetaDelta := true }) [addBorrowsF]

@[spec]
theorem setRetLiveVars_spec {post : Unit → RAssn}
    : ⦃fun ctx _st c s => post () ctx ⟨addBorrowsF ctx {}⟩ c s⦄ setRetLiveVars ⦃post; epost⦄ := by
  vcgen [setRetLiveVars, modifyLive]
  all_goals exact ‹_›

@[spec]
theorem getVarInfo_spec (x : FVarId) {post : VarInfo → RAssn}
    : ⦃fun ctx st c s => post (ctx.varMap.get! x) ctx st c s⦄ getVarInfo x ⦃post; epost⦄ := by
  vcgen [getVarInfo]

@[spec]
theorem getJpLiveVars_spec (x : FVarId) {post : LiveVars → RAssn}
    : ⦃fun ctx st c s => post (ctx.jpLiveVarMap.get! x) ctx st c s⦄
      getJpLiveVars x
      ⦃post; epost⦄ := by
  vcgen [getJpLiveVars]

@[spec]
theorem isLive_spec (x : FVarId) {post : Bool → RAssn}
    : ⦃fun ctx st c s => post (st.liveVars.vars.contains x) ctx st c s⦄ isLive x ⦃post; epost⦄ := by
  vcgen [isLive]

@[spec]
theorem isBorrowed_spec (x : FVarId) {post : Bool → RAssn}
    : ⦃fun ctx st c s => post (st.liveVars.borrows.contains x) ctx st c s⦄
      isBorrowed x
      ⦃post; epost⦄ := by
  vcgen [isBorrowed]

@[spec]
theorem addInc_spec (x : FVarId) (k : Code .impure) (n : Nat)
    : ⦃fun ctx st c s => post (addIncF ctx x k n) ctx st c s⦄ addInc x k n ⦃post; epost⦄ := by
  vcgen [addInc]
  all_goals simp_all [addIncF]

@[spec]
theorem addDec_spec (x : FVarId) (k : Code .impure)
    : ⦃fun ctx st c s => post (addDecF ctx x k) ctx st c s⦄ addDec x k ⦃post; epost⦄ := by
  vcgen [addDec]
  all_goals simp_all [addDecF]

@[spec]
theorem addDecIfNeeded_spec (x : FVarId) (k : Code .impure)
    : ⦃fun ctx st c s => post (addDecIfNeededF ctx st.liveVars x k) ctx st c s⦄
      addDecIfNeeded x k
      ⦃post; epost⦄ := by
  vcgen [addDecIfNeeded]
  all_goals simp_all [addDecIfNeededF]

@[spec]
theorem addIncBeforeAux_spec (args : Array (Arg .impure)) (pred : Nat → Bool) (k : Code .impure)
    : ⦃fun ctx st c s => post (addIncBeforeF ctx st.liveVars args pred k) ctx st c s⦄
      addIncBeforeAux args pred k
      ⦃post; epost⦄ := by
  unfold addIncBeforeAux
  simp only [Std.Rco.forIn'_eq_forIn'_toList]
  vcgen invariants
    · fun pref _ (acc : Code .impure) ctx st c s =>
        acc = (List.range pref.length).foldl (incStep ctx st.liveVars args pred) k
          ∧ post (addIncBeforeF ctx st.liveVars args pred k) ctx st c s
  all_goals simp only [addIncBeforeF] at *
  all_goals try obtain ⟨rfl, hlt⟩ := range_eq_append ‹_›
  all_goals try rw [getElem!_pos args _ ‹_›]
  all_goals simp_all [range_foldl_succ, incStep]
  all_goals (split <;> simp_all)

@[spec]
theorem addDecAfterFullApp_spec
    (args : Array (Arg .impure)) (ps : Array (Param .impure)) (k : Code .impure)
    : ⦃fun ctx st c s => post (addDecAfterFullAppF ctx st.liveVars args ps k) ctx st c s⦄
      addDecAfterFullApp args ps k
      ⦃post; epost⦄ := by
  unfold addDecAfterFullApp
  simp only [Std.Rco.forIn'_eq_forIn'_toList]
  vcgen invariants
    · fun pref _ (acc : Code .impure) ctx st c s =>
        acc = (List.range pref.length).foldl (decStep ctx st.liveVars args ps) k
          ∧ post (addDecAfterFullAppF ctx st.liveVars args ps k) ctx st c s
  all_goals simp only [addDecAfterFullAppF] at *
  all_goals try obtain ⟨rfl, hlt⟩ := range_eq_append ‹_›
  all_goals try rw [getElem!_pos args _ ‹_›]
  all_goals simp_all [range_foldl_succ, decStep]
  all_goals (split <;> simp_all)

@[spec]
theorem addDecForDeadParams_spec (ps : Array (Param .impure)) (k : Code .impure)
    : ⦃fun ctx st c s =>
      post (addDecForDeadParamsF ctx ps k st.liveVars).1 ctx
        ⟨(addDecForDeadParamsF ctx ps k st.liveVars).2⟩ c s⦄
      addDecForDeadParams ps k
      ⦃post; epost⦄ := by
  unfold addDecForDeadParams addDecForDeadParamsF
  rcases ps with ⟨l⟩
  simp only [List.foldlM_toArray, ← Array.foldl_toList]
  induction l generalizing k post with
  | nil => simp only [List.foldlM_nil, List.foldl_nil]; vcgen; all_goals exact ‹_›
  | cons p l ih =>
    simp only [List.foldlM_cons, List.foldl_cons]
    vcgen [ih]
    all_goals exact ‹_›

theorem foldlM_pure_spec
    {β γ : Type} (xs : Array γ) (f : β → γ → RcM β) (g : Context → β → γ → β)
    (hf : ∀ b a (post : β → RAssn) (epost : Exception → Prop),
      ⦃fun ctx st c s => post (g ctx b a) ctx st c s⦄ f b a ⦃post; epost⦄)
    (b₀ : β) (post : β → RAssn)
    (epost : Exception → Prop)
    : ⦃fun ctx st c s => post (xs.foldl (g ctx) b₀) ctx st c s⦄ xs.foldlM f b₀ ⦃post; epost⦄ := by
  rcases xs with ⟨l⟩
  simp only [List.foldlM_toArray, ← Array.foldl_toList]
  induction l generalizing b₀ with
  | nil => simp only [List.foldlM_nil, List.foldl_nil]; vcgen; all_goals exact ‹_›
  | cons a l ih =>
    simp only [List.foldlM_cons, List.foldl_cons]
    have := hf b₀ a
    vcgen [ih]
    all_goals exact ‹_›

@[spec]
theorem foldlM_addDec_spec (xs : Array (FVarId × Nat)) (k : Code .impure)
    : ⦃fun ctx st c s => post (xs.foldl (init := k) fun k (v, _) => addDecF ctx v k) ctx st c s⦄
      xs.foldlM (init := k) (fun k (v, _) => addDec v k)
      ⦃post; epost⦄ :=
  foldlM_pure_spec xs _
    (fun ctx k (v, _) => addDecF ctx v k)
    (fun _ _ _ _ => addDec_spec _ _)
    k post epost

@[spec]
theorem foldlM_addInc_spec (xs : Array (FVarId × Nat)) (k : Code .impure)
    : ⦃fun ctx st c s => post (xs.foldl (init := k) fun k (v, _) => addIncF ctx v k) ctx st c s⦄
      xs.foldlM (init := k) (fun k (v, _) => addInc v k)
      ⦃post; epost⦄ :=
  foldlM_pure_spec xs _
    (fun ctx k (v, _) => addIncF ctx v k)
    (fun _ _ _ _ => addInc_spec _ _ _)
    k post epost

theorem addPrologForAlt_spec₀ (altL : LiveVars) (k₀ : Code .impure) (ctx₀ : Context) (st₀ : State)
    : ⦃fun ctx st c s =>
      ctx = ctx₀ ∧ st = st₀ ∧ post (addPrologF ctx₀ st₀.liveVars altL k₀) ctx st c s⦄
      addPrologForAlt altL k₀
      ⦃post; epost⦄ := by
  unfold addPrologForAlt
  simp only [Std.HashSet.forIn_eq_forIn_toList]
  vcgen invariants
    · fun pref _ (acc : Array (FVarId × Nat) × Array (FVarId × Nat)) ctx st c s =>
        ctx = ctx₀ ∧ st = st₀
          ∧ acc
            = (
              (pref.filterMap fun x =>
                let info := ctx₀.varMap.get! x
                if altL.vars.contains x && st₀.liveVars.borrows.contains x
                    && ! altL.borrows.contains x then
                  some (x, info.idx)
                else
                  none).toArray,
              (pref.filterMap fun x =>
                let info := ctx₀.varMap.get! x
                if ! altL.vars.contains x && info.isPossibleRef
                    && ! st₀.liveVars.borrows.contains x then
                  some (x, info.idx)
                else
                  none).toArray
            )
          ∧ post (addPrologF ctx₀ st₀.liveVars altL k₀) ctx st c s
    · fun pref _ (acc : Code .impure) ctx st c s =>
        ctx = ctx₀ ∧ st = st₀ ∧ acc = pref.foldl (init := k₀) (fun k (v, _) => addDecF ctx₀ v k)
          ∧ post (addPrologF ctx₀ st₀.liveVars altL k₀) ctx st c s
    · fun pref _ (acc : Code .impure) ctx st c s =>
        ctx = ctx₀ ∧ st = st₀
          ∧ acc
            = pref.foldl
              (init :=
                ((prologDecs ctx₀ st₀.liveVars altL).toArray.qsort (fun (_, i₁) (_, i₂) =>
                  i₁ < i₂)).foldl (init := k₀) (fun k (v, _) => addDecF ctx₀ v k))
              (fun k (v, _) => addIncF ctx₀ v k)
          ∧ post (addPrologF ctx₀ st₀.liveVars altL k₀) ctx st c s
  all_goals try subst_vars
  all_goals simp only [Prod.mk.injEq] at *
  all_goals try (obtain ⟨rfl, rfl⟩ := ‹_ = _ ∧ _ = _›)
  all_goals simp_all [addPrologF, prologDecs, prologIncs]

@[spec]
theorem addPrologForAlt_spec (altL : LiveVars) (k : Code .impure)
    : ⦃fun ctx st c s => post (addPrologF ctx st.liveVars altL k) ctx st c s⦄
      addPrologForAlt altL k
      ⦃post; epost⦄ := by
  rw [RcM.triple_iff]
  intro ctx st c s h
  exact RcM.triple_iff.1 (addPrologForAlt_spec₀ altL k ctx st (post := post) (epost := epost)) ctx
    st c s ⟨rfl, rfl, h⟩

/--
What `explicitRc` keeps of the state of `CompilerM`: the store, the join point parameters and the
name generator.
-/
def SRel (s s' : CompilerM.State) : Prop :=
  StoreEq s s'
    ∧ (∀ j : FVarId,
      ((s'.lctx.funDecls .impure)[j]?).map FunDecl.params
        = ((s.lctx.funDecls .impure)[j]?).map FunDecl.params)
    ∧ s'.ngen = s.ngen

theorem SRel.refl (s : CompilerM.State) : SRel s s := ⟨.refl s, fun _ => rfl, rfl⟩

theorem SRel.trans {s₁ s₂ s₃ : CompilerM.State} (h₁ : SRel s₁ s₂) (h₂ : SRel s₂ s₃) : SRel s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, fun j => (h₂.2.1 j).trans (h₁.2.1 j), h₂.2.2.trans h₁.2.2⟩

theorem SRel.addLetDecl (s : CompilerM.State) (d : LetDecl .impure)
    : SRel s { s with lctx := s.lctx.addLetDecl d } :=
  ⟨.refl s, fun _ => rfl, rfl⟩

theorem SRel.addFunDecl
    (s : CompilerM.State) (d d' : FunDecl .impure)
    (h : (s.lctx.funDecls .impure)[d.fvarId]? = some d') (hp : d'.params = d.params)
    : SRel s { s with lctx := s.lctx.addFunDecl d } := by
  refine ⟨.refl s, fun j => ?_, rfl⟩
  simp only [LCtx.addFunDecl, LCtx.funDecls] at h ⊢
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i hj; simp only [beq_iff_eq] at hj; subst hj; rw [h]; simp [hp]
  · rfl

def sigP (sigs : Std.HashMap Name (Signature .impure)) (f : Name) : Array (Param .impure) :=
  (sigs[f]?).get!.params

/-- The `let` declaration that `explicitRc` outputs for `decl`. -/
def letOut (L : LiveVars) (decl : LetDecl .impure) : LetDecl .impure :=
  { decl with value := borrowedValue L decl.fvarId decl.value }

/-- The state after `LetDecl.explicitRc` on `decl`: full applications are written back. -/
def letState (L : LiveVars) (decl : LetDecl .impure) (s : CompilerM.State) : CompilerM.State :=
  match decl.value with
  | .fap .. => { s with lctx := s.lctx.addLetDecl (letOut L decl) }
  | _ => s

theorem SRel.letState (L : LiveVars) (decl : LetDecl .impure) (s : CompilerM.State)
    : SRel s (letState L decl s) := by
  unfold ExplicitRcModel.letState
  split
  · exact SRel.addLetDecl s _
  · exact SRel.refl s

theorem LetDecl.explicitRc_spec
    (code : Code .impure) (decl : LetDecl .impure)
    (k : Code .impure) (hcode : ∃ d k', code = .let d k') (hv : ∀ y h, decl.value ≠ .isShared y h)
    : ⦃fun ctx st c s =>
      post (letCodeF (sigP s.impureSigs) ctx st.liveVars decl k) ctx
        ⟨letLiveF ctx st.liveVars decl⟩ c (letState st.liveVars decl s)⦄
      decl.explicitRc code k
      ⦃post; epost⦄ := by
  obtain ⟨d, k', rfl⟩ := hcode
  unfold LetDecl.explicitRc
  split
  all_goals first | (exfalso; exact hv _ _ ‹_›) | skip
  all_goals vcgen [addIncBefore, addIncBeforeConsumeAll, useLetValue_spec _ hv]
  all_goals
    have hp := ‹post _ _ _ _ (letState _ _ _)›
    have hd := ‹decl.value = _›
    simp only [letCodeF, letLiveF, letState, letOut, hd, borrowedValue] at hp
    simp only [Code.updateLet!_eq, Ref.Code.updateLet, sigP] at *
    try simp only [hd]
  all_goals
    first
    | exact hp
    | (simp_all (config := { zetaDelta := true }) [Ref.Code.updateLet]; done)
    | (
        simp (config := { zetaDelta := true }) only [Code.updateLet!_eq, Ref.Code.updateLet, hd]
          at *
        repeat' split at hp
        all_goals first | exact hp | (exfalso; simp_all; done)
      )

/-! ## Inserted RC prefix -/

/--
`k'` is `k` with `inc` and `dec` instructions in front generated in `ctx`, whose target variables
satisfy `PI` (for `inc`) and `PD` (for `dec`).
-/
inductive Code.RcPrefix (ctx : Context) (PI PD : FVarId → Prop)
    : Code .impure → Code .impure → Prop
  | refl (k : Code .impure) : Code.RcPrefix ctx PI PD k k
  | inc {k k' x n p h}
    : Code.RcPrefix ctx PI PD k k' → 0 < n → PI x
      → Code.RcPrefix ctx PI PD k (.inc x n (!(ctx.varMap.get! x).isDefiniteRef) p k' h)
  | decAnnot {k k' x ci p h}
    : Code.RcPrefix ctx PI PD k k' → PD x → (ctx.varMap.get! x).ctorInfo = some ci
      → Code.RcPrefix ctx PI PD k (.dec x 1 false p (some ci.size) k' h)
  | decPlain {k k' x p h}
    : Code.RcPrefix ctx PI PD k k' → PD x
      → Code.RcPrefix ctx PI PD k (.dec x 1 (!(ctx.varMap.get! x).isDefiniteRef) p none k' h)

namespace Code.RcPrefix

variable {ctx : Context} {PI PD PI' PD' : FVarId → Prop}

theorem trans {a b c : Code .impure}
    (h₁ : Code.RcPrefix ctx PI PD a b) : Code.RcPrefix ctx PI PD b c → Code.RcPrefix ctx PI PD a c
  | .refl _ => h₁
  | .inc h hn hx => .inc (trans h₁ h) hn hx
  | .decAnnot h hx hci => .decAnnot (trans h₁ h) hx hci
  | .decPlain h hx => .decPlain (trans h₁ h) hx

theorem mono (hI : ∀ x, PI x → PI' x) (hD : ∀ x, PD x → PD' x) {k k' : Code .impure}
    : Code.RcPrefix ctx PI PD k k' → Code.RcPrefix ctx PI' PD' k k'
  | .refl _ => .refl _
  | .inc h hn hx => .inc (mono hI hD h) hn (hI _ hx)
  | .decAnnot h hx hci => .decAnnot (mono hI hD h) (hD _ hx) hci
  | .decPlain h hx => .decPlain (mono hI hD h) (hD _ hx)

theorem inLCtx {l : LCtx} {k k' : Code .impure} (h : Code.RcPrefix ctx PI PD k k')
    (hk : Sem.Code.InLCtx l k) : Sem.Code.InLCtx l k' := by
  induction h with
  | refl => exact hk
  | inc _ _ _ ih | decAnnot _ _ _ ih | decPlain _ _ ih => exact ⟨trivial, ih⟩

theorem binders {k k' : Code .impure} (h : Code.RcPrefix ctx PI PD k k')
    : Sem.Code.binders k' = Sem.Code.binders k := by
  induction h with
  | refl => rfl
  | inc _ _ _ ih | decAnnot _ _ _ ih | decPlain _ _ ih => simpa only [Sem.Code.binders] using ih

end Code.RcPrefix

theorem getElem!_mem_args
    {args : Array (Arg .impure)} {i : Nat} (hi : i < args.size)
    {x : FVarId} (h : args[i]! = .fvar x)
    : Arg.fvar x ∈ args := by
  grind

theorem rcPrefix_addIncF
    {ctx : Context} {PI PD : FVarId → Prop} {x : FVarId} (hx : PI x) (k : Code .impure) (n : Nat)
    : Code.RcPrefix ctx PI PD k (addIncF ctx x k n) := by
  unfold ExplicitRcModel.addIncF
  split
  · exact .refl _
  · rename_i hn; exact .inc (.refl _) (Nat.pos_of_ne_zero (by simpa using hn)) hx

theorem rcPrefix_addDecF
    {ctx : Context} {PI PD : FVarId → Prop} {x : FVarId} (hx : PD x) (k : Code .impure)
    : Code.RcPrefix ctx PI PD k (addDecF ctx x k) := by
  unfold ExplicitRcModel.addDecF
  dsimp only
  split
  · rename_i ci hci
    split
    · exact .decAnnot (.refl _) hx hci
    · exact .refl _
  · exact .decPlain (.refl _) hx

theorem rcPrefix_addDecIfNeededF
    {ctx : Context} {PI PD : FVarId → Prop} {L : LiveVars} {x : FVarId}
    (hx : L.vars.contains x = false → PD x) (k : Code .impure)
    : Code.RcPrefix ctx PI PD k (addDecIfNeededF ctx L x k) := by
  unfold ExplicitRcModel.addDecIfNeededF
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact rcPrefix_addDecF (hx hc.2) k
  · exact .refl _

theorem rcPrefix_foldl
    {α : Type} {ctx : Context} {PI PD : FVarId → Prop} {k₀ : Code .impure}
    (f : Code .impure → α → Code .impure) (l : List α)
    (hf : ∀ k a, a ∈ l → Code.RcPrefix ctx PI PD k₀ k → Code.RcPrefix ctx PI PD k₀ (f k a))
    : ∀ {k : Code .impure}, Code.RcPrefix ctx PI PD k₀ k → Code.RcPrefix ctx PI PD k₀ (l.foldl f k) := by
  induction l with
  | nil => exact fun h => h
  | cons a l ih =>
    intro k h
    exact ih (fun k b hb hk => hf k b (.tail _ hb) hk) (hf _ a (.head _) h)

theorem rcPrefix_addIncBeforeF
    (ctx : Context) (L : LiveVars) (args : Array (Arg .impure)) (pred : Nat → Bool)
    (k : Code .impure)
    : Code.RcPrefix ctx (fun x => Arg.fvar x ∈ args) (fun _ => False)
      k (addIncBeforeF ctx L args pred k) := by
  refine rcPrefix_foldl _ _ (fun k i hi hk => ?_) (.refl k)
  unfold incStep
  split
  · rename_i x hx
    dsimp only
    split
    · exact hk
    · exact hk.trans (rcPrefix_addIncF (getElem!_mem_args (List.mem_range.1 hi) hx) _ _)
  · exact hk

theorem rcPrefix_addDecAfterFullAppF
    (ctx : Context) (L : LiveVars) (args : Array (Arg .impure)) (ps : Array (Param .impure))
    (k : Code .impure)
    : Code.RcPrefix ctx (fun _ => False)
      (fun x => Arg.fvar x ∈ args ∧ L.vars.contains x = false)
      k (addDecAfterFullAppF ctx L args ps k) := by
  refine rcPrefix_foldl _ _ (fun k i hi hk => ?_) (.refl k)
  unfold decStep
  split
  · exact hk
  · rename_i x hx
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hk.trans (rcPrefix_addDecF ⟨getElem!_mem_args (List.mem_range.1 hi) hx, hc.1.2⟩ _)
    · exact hk

theorem rcPrefix_addPrologF (ctx : Context) (L altL : LiveVars) (k : Code .impure)
    : Code.RcPrefix ctx
      (fun y => L.vars.contains y = true)
      (fun y => L.vars.contains y = true ∧ altL.vars.contains y = false)
      k (addPrologF ctx L altL k) := by
  unfold ExplicitRcModel.addPrologF
  simp only [← Array.foldl_toList]
  refine rcPrefix_foldl _ _ (fun k a ha hk => ?_)
    (rcPrefix_foldl _ _ (fun k a ha hk => ?_) (.refl k))
  · have ha' : a ∈ prologIncs ctx L altL := by simpa using (qsort_perm _ _).mem_iff.1 ha
    obtain ⟨y, hy, he⟩ := List.mem_filterMap.1 ha'
    dsimp only at he
    split at he
    · cases he
      exact hk.trans (rcPrefix_addIncF (Std.HashSet.mem_iff_contains.1 (Std.HashSet.mem_toList.1 hy)) _ _)
    · cases he
  · have ha' : a ∈ prologDecs ctx L altL := by simpa using (qsort_perm _ _).mem_iff.1 ha
    obtain ⟨y, hy, he⟩ := List.mem_filterMap.1 ha'
    dsimp only at he
    split at he
    · rename_i hc
      cases he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hk.trans (rcPrefix_addDecF
        ⟨Std.HashSet.mem_iff_contains.1 (Std.HashSet.mem_toList.1 hy), hc.1.1⟩ _)
    · cases he

theorem rcPrefix_addDecForDeadParamsF
    (ctx : Context) (ps : Array (Param .impure)) (k : Code .impure) (L : LiveVars)
    : Code.RcPrefix ctx (fun _ => False) (fun _ => True)
      k (addDecForDeadParamsF ctx ps k L).1 := by
  unfold ExplicitRcModel.addDecForDeadParamsF
  simp only [← Array.foldl_toList]
  suffices ∀ (l : List (Param .impure)) (p : Code .impure × LiveVars),
      Code.RcPrefix ctx (fun _ => False) (fun _ => True) k p.1
        → Code.RcPrefix ctx (fun _ => False) (fun _ => True) k
          (l.foldl
            (fun (k, L) p => (addDecIfNeededF ctx L p.fvarId k, L.erase p.fvarId)) p).1 from
    this _ _ (.refl k)
  intro l
  induction l with
  | nil => intro p hp; exact hp
  | cons a l ih => intro p hp; exact ih _ (hp.trans (rcPrefix_addDecIfNeededF (fun _ => trivial) _))

theorem rcPrefix_deadFold_nodup
    (ctx : Context) (ps : List (Param .impure)) (hnd : (ps.map (·.fvarId)).Nodup)
    (k : Code .impure) (L : LiveVars)
    : Code.RcPrefix ctx (fun _ => False)
      (fun x => x ∈ ps.map (·.fvarId) ∧ L.vars.contains x = false)
      k (ps.foldl (fun (k, L) p => (addDecIfNeededF ctx L p.fvarId k, L.erase p.fvarId)) (k, L)).1 := by
  suffices ∀ (l : List (Param .impure)) (k₁ : Code .impure) (L' : LiveVars),
      (l.map (·.fvarId)).Nodup
        → (∀ p ∈ l, p.fvarId ∈ ps.map (·.fvarId))
        → (∀ p ∈ l, L'.vars.contains p.fvarId = L.vars.contains p.fvarId)
        → Code.RcPrefix ctx (fun _ => False)
            (fun x => x ∈ ps.map (·.fvarId) ∧ L.vars.contains x = false) k k₁
        → Code.RcPrefix ctx (fun _ => False)
            (fun x => x ∈ ps.map (·.fvarId) ∧ L.vars.contains x = false) k
            (l.foldl (fun (k, L) p => (addDecIfNeededF ctx L p.fvarId k, L.erase p.fvarId)) (k₁, L')).1 from
    this ps k L hnd (fun p hp => List.mem_map_of_mem hp) (fun _ _ => rfl) (.refl k)
  intro l
  induction l with
  | nil => intro _ _ _ _ _ hk; exact hk
  | cons p l ih =>
    intro k₁ L' hnd hmem hL' hk
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rw [List.foldl_cons]
    refine ih _ _ hnd.2 (fun q hq => hmem q (.tail _ hq)) (fun q hq => ?_) ?_
    · have hne : (p.fvarId == q.fvarId) = false := by
        simpa [beq_eq_false_iff_ne] using fun he => hnd.1 q hq he.symm
      simp only [LiveVars.erase, Std.HashSet.contains_erase, hne]
      exact hL' q (.tail _ hq)
    · exact hk.trans (rcPrefix_addDecIfNeededF (fun hc => ⟨hmem p (.head _), hL' p (.head _) ▸ hc⟩) _)

theorem rcPrefix_letCodeF
    (sp : Name → Array (Param .impure)) (ctx : Context) (L : LiveVars) (decl : LetDecl .impure)
    (k : Code .impure)
    : ∃ k',
      Code.RcPrefix ctx
        (fun y => y = decl.fvarId)
        (fun y => (y = decl.fvarId ∨ Sem.LetValue.fv decl.value y) ∧ L.vars.contains y = false)
        k k'
      ∧ Code.RcPrefix ctx
        (Sem.LetValue.fv decl.value)
        (fun _ => False)
        (.let (letOut L decl) k') (letCodeF sp ctx L decl k) := by
  obtain ⟨x, bn, ty, v⟩ := decl
  have hk : Code.RcPrefix ctx
      (fun y => y = x)
      (fun y => (y = x ∨ Sem.LetValue.fv v y) ∧ L.vars.contains y = false)
      k (addDecIfNeededF ctx L x k) :=
    rcPrefix_addDecIfNeededF (fun hc => ⟨.inl rfl, hc⟩) k
  have hy
      : ∀ {y : FVarId}, Sem.LetValue.fv v y → ∀ k₀,
        Code.RcPrefix ctx
          (fun z => z = x)
          (fun z => (z = x ∨ Sem.LetValue.fv v z) ∧ L.vars.contains z = false)
          k₀ (addDecIfNeededF ctx L y k₀) := fun hf k₀ =>
    rcPrefix_addDecIfNeededF (fun hc => ⟨.inr hf, hc⟩) k₀
  cases v with
  | ctor _ args _ | pap _ args _ =>
    exact ⟨_, hk, (rcPrefix_addIncBeforeF ctx L args _ _).mono (fun _ h => h) (fun _ h => h)⟩
  | reuse _ _ _ args _ =>
    exact ⟨_, hk, (rcPrefix_addIncBeforeF ctx L args _ _).mono (fun _ h => .inr h) (fun _ h => h)⟩
  | oproj _ y _ =>
    refine ⟨_, ?_, .refl _⟩
    dsimp only [letCodeF]
    split
    · exact hk.trans (hy rfl _)
    · exact (hk.trans (hy rfl _)).trans (rcPrefix_addIncF (PI := fun y => y = x) rfl _ _)
  | uproj _ y _ | sproj _ _ y _ | unbox y _ =>
    exact ⟨_, hk.trans (hy rfl _), .refl _⟩
  | fap f args _ =>
    exact ⟨_,
      hk.trans ((rcPrefix_addDecAfterFullAppF ctx L args _ _).mono
        (fun _ h => h.elim) (fun _ ⟨ha, hc⟩ => ⟨.inr ha, hc⟩)),
      (rcPrefix_addIncBeforeF ctx L args _ _).mono (fun _ h => h) (fun _ h => h)⟩
  | fvar f args =>
    exact ⟨_, hk, (rcPrefix_addIncBeforeF ctx L (args.push (.fvar f)) _ _).mono
      (fun _ h => by rcases Array.mem_push.1 h with h | h; exact .inr h; cases h; exact .inl rfl)
      (fun _ h => h)⟩
  | lit | erased | box | reset | isShared | proj | const =>
    exact ⟨_, hk, .refl _⟩

/-! ## Combinators -/

def jpP (lctx : LCtx) (j : FVarId) : Array (Param .impure) :=
  ((lctx.funDecls .impure)[j]?).get!.params

theorem SRel.jpP {s s' : CompilerM.State} (h : SRel s s') : jpP s'.lctx = jpP s.lctx := by
  funext j
  have := h.2.1 j
  unfold ExplicitRcModel.jpP
  cases h₁ : (s'.lctx.funDecls .impure)[j]? <;> cases h₂ : (s.lctx.funDecls .impure)[j]?
    <;> simp_all

theorem SRel.sigP {s s' : CompilerM.State} (h : SRel s s')
    : sigP s'.impureSigs = sigP s.impureSigs := by
  rw [h.1.2.1]

/-! ## `Code.explicitRc` -/

mutual

/-- The constructs that `explicitRc` handles. -/
def Code.RcSupported : Code .impure → Prop
  | .let decl k => (∀ y h, decl.value ≠ .isShared y h) ∧ Code.RcSupported k
  | .jp ⟨_, _, _, _, b⟩ k => Code.RcSupported b ∧ Code.RcSupported k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.RcSupported alts
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => Code.RcSupported k
  | .jmp .. | .return .. | .unreach .. => True
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. | .fun .. => False

def Alts.RcSupported : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts => Code.RcSupported k ∧ Alts.RcSupported alts
  | .alt .. :: _ => False

end

/-- Running `x` in `ctx` from `st` returns `a` in `st'`, keeps `SRel s₀`, and relates `s` to `s'` by `R`. -/
def RunsTo (s₀ : CompilerM.State) (x : RcM α) (ctx : Context) (st : State) (a : α) (st' : State)
    (R : CompilerM.State → CompilerM.State → Prop := fun s s' => s' = s)
    : Prop :=
  ∀ c s, SRel s₀ s → ∃ s', x ctx st c s = .ok ((a, st'), s') ∧ SRel s₀ s' ∧ R s s'

theorem RunsTo.bind
    {β : Type} {f : α → RcM β} {st₁ st₂ : State} {a : α} {b : β}
    {R₁ R₂ R : CompilerM.State → CompilerM.State → Prop}
    (hx : RunsTo s₀ x ctx st a st₁ R₁) (hf : RunsTo s₀ (f a) ctx st₁ b st₂ R₂)
    (hR : ∀ s s₁ s₂, R₁ s s₁ → R₂ s₁ s₂ → R s s₂ := by rintro _ _ _ rfl rfl; rfl)
    : RunsTo s₀ (x >>= f) ctx st b st₂ R := by
  intro c s hs
  obtain ⟨s₁, hx, hs₁, hr₁⟩ := hx c s hs
  obtain ⟨s₂, hf, hs₂, hr₂⟩ := hf c s₁ hs₁
  refine ⟨s₂, ?_, hs₂, hR s s₁ s₂ hr₁ hr₂⟩
  have hx'
      : StateT.run (ReaderT.run (StateT.run (ReaderT.run x ctx) st) c) s
        = Except.ok ((a, st₁), s₁) :=
    hx
  have hf'
      : StateT.run (ReaderT.run (StateT.run (ReaderT.run (f a) ctx) st₁) c) s₁
        = Except.ok ((b, st₂), s₂) :=
    hf
  show StateT.run (ReaderT.run (StateT.run (ReaderT.run (x >>= f) ctx) st) c) s = _
  simp only [ReaderT.run_bind, StateT.run_bind, hx']
  exact hf'

theorem RunsTo.pure (a : α) : RunsTo s₀ (Pure.pure a : RcM α) ctx st a st := fun _ s hs =>
  ⟨s, rfl, hs, rfl⟩

theorem RunsTo.congr
    {st' st'' : State} {a b : α} {R : CompilerM.State → CompilerM.State → Prop}
    (h : RunsTo s₀ x ctx st a st' R) (hab : a = b) (hst : st' = st'')
    : RunsTo s₀ x ctx st b st'' R :=
  hab ▸ hst ▸ h

theorem RunsTo.mono
    {st' : State} {a : α} {R R' : CompilerM.State → CompilerM.State → Prop}
    (h : RunsTo s₀ x ctx st a st' R) (hR : ∀ s s', R s s' → R' s s')
    : RunsTo s₀ x ctx st a st' R' := fun c s hs =>
  let ⟨s', h1, h2, h3⟩ := h c s hs
  ⟨s', h1, h2, hR _ _ h3⟩

theorem RunsTo.withReader
    {f : Context → Context} {st' : State} {a : α} {R : CompilerM.State → CompilerM.State → Prop}
    (h : RunsTo s₀ x (f ctx) st a st' R)
    : RunsTo s₀ (withReader f x : RcM α) ctx st a st' R :=
  h

theorem RunsTo.of_pure {st' : State} {a : α} (h : ∀ c s, x ctx st c s = .ok ((a, st'), s))
    : RunsTo s₀ x ctx st a st' := fun c s hs =>
  ⟨s, h c s, hs, rfl⟩

/-- A program that does not change the state of `CompilerM`, described by a backward triple. -/
theorem runs_of_triple
    {F : Context → State → α} {G : Context → State → State}
    (h : ∀ (post : α → RAssn) (epost : Exception → Prop),
      ⦃fun ctx st c s => post (F ctx st) ctx (G ctx st) c s⦄ x ⦃post; epost⦄)
    (ctx : Context) (st : State) (c : CompilerM.Context) (s : CompilerM.State)
    : x ctx st c s = .ok ((F ctx st, G ctx st), s) := by
  have :=
    RcM.triple_iff.1
      (h (fun a ctx' st' c' s' => a = F ctx st ∧ st' = G ctx st ∧ s' = s) (fun _ => False)) ctx st c
      s ⟨rfl, rfl, rfl⟩
  split at this
  · rename_i heq; obtain ⟨rfl, rfl, rfl⟩ := this; exact heq
  · exact this.elim

theorem RunsTo.of_triple
    {F : Context → State → α} {G : Context → State → State}
    (h : ∀ (post : α → RAssn) (epost : Exception → Prop),
      ⦃fun ctx st c s => post (F ctx st) ctx (G ctx st) c s⦄ x ⦃post; epost⦄)
    (ctx : Context) (st : State)
    : RunsTo s₀ x ctx st (F ctx st) (G ctx st) :=
  RunsTo.of_pure (runs_of_triple h ctx st)

theorem RunsTo.step
    {β : Type} {f : α → RcM β} {F : Context → State → α} {G : Context → State → State}
    {st' : State} {b : β} {R : CompilerM.State → CompilerM.State → Prop}
    (h : ∀ (post : α → RAssn) (epost : Exception → Prop),
      ⦃fun ctx st c s => post (F ctx st) ctx (G ctx st) c s⦄ x ⦃post; epost⦄)
    (hf : RunsTo s₀ (f (F ctx st)) ctx (G ctx st) b st' R)
    : RunsTo s₀ (x >>= f) ctx st b st' R :=
  RunsTo.bind (RunsTo.of_triple h ctx st) hf (fun _ _ _ h1 h2 => h1 ▸ h2)

theorem runs_letDecl
    (code : Code .impure) (decl : LetDecl .impure)
    (k : Code .impure) (hcode : ∃ d k', code = .let d k') (hv : ∀ y h, decl.value ≠ .isShared y h)
    (ctx st)
    : RunsTo s₀ (decl.explicitRc code k) ctx st
      (letCodeF (sigP s₀.impureSigs) ctx st.liveVars decl k) ⟨letLiveF ctx st.liveVars decl⟩
      (fun s s' => s' = letState st.liveVars decl s) := by
  intro c s hs
  have :=
    RcM.triple_iff.1
      (LetDecl.explicitRc_spec code decl k hcode hv
        (post := fun r ctx' st' c' s' =>
          r = letCodeF (sigP s₀.impureSigs) ctx st.liveVars decl k
            ∧ st' = ⟨letLiveF ctx st.liveVars decl⟩ ∧ s' = letState st.liveVars decl s)
        (epost := fun _ => False))
      ctx st c s ⟨by rw [hs.sigP], rfl, rfl⟩
  split at this
  · rename_i heq; obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨_, heq, hs.trans (SRel.letState _ _ _), rfl⟩
  · exact this.elim

theorem withCollectLiveVars_eq
    (x : RcM α) (ctx : Context) (st : State) (c : CompilerM.Context) (s : CompilerM.State)
    : withCollectLiveVars x ctx st c s
      = match x ctx ⟨{}⟩ c s with
        | .ok ((a, st'), s') => .ok (((a, st'.liveVars), st), s')
        | .error e => .error e := by
  simp only [withCollectLiveVars, modifyLive, bind, ReaderT.bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    ReaderT.pure, StateT.pure, liftM, monadLift, MonadLift.monadLift, Except.pure, Except.bind,
    MonadLiftT.monadLift]
  split <;> simp_all

theorem RunsTo.withCollectLiveVars {st' : State} {a : α}
    {R : CompilerM.State → CompilerM.State → Prop}
    (h : RunsTo s₀ x ctx ⟨{}⟩ a st' R)
    : RunsTo s₀ (withCollectLiveVars x) ctx st (a, st'.liveVars) st R := by
  intro c s hs
  obtain ⟨s', hx, hs', hr⟩ := h c s hs
  exact ⟨s', by rw [withCollectLiveVars_eq, hx], hs', hr⟩

theorem RunsTo.list_mapM
    {β : Type}
    (l : List α) (f : α → RcM β) (g : α → β) (hf : ∀ a ∈ l, RunsTo s₀ (f a) ctx st (g a) st)
    : RunsTo s₀ (l.mapM f) ctx st (l.map g) st := by
  induction l with
  | nil => exact RunsTo.pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    refine RunsTo.bind (hf a (by simp))
      (RunsTo.bind (ih fun b hb => hf b (by simp [hb])) (RunsTo.pure _)
        (fun _ _ _ h1 h2 => h1 ▸ h2))
      (fun _ _ _ h1 h2 => h1 ▸ h2)

theorem RunsTo.array_mapM
    {β : Type}
    (xs : Array α) (f : α → RcM β) (g : α → β) (hf : ∀ a ∈ xs, RunsTo s₀ (f a) ctx st (g a) st)
    : RunsTo s₀ (xs.mapM f) ctx st (xs.map g) st := by
  rcases xs with ⟨l⟩
  rw [List.mapM_toArray]
  simp only [List.map_toArray]
  rw [← bind_pure_comp]
  exact RunsTo.bind (RunsTo.list_mapM l f g fun a ha => hf a (by simpa using ha))
    (RunsTo.pure _) (fun _ _ _ h1 h2 => h1 ▸ h2)

theorem runs_findFunDecl_bind
    {β : Type}
    (j : FVarId) (f : Option (FunDecl .impure) → RcM β)
    {st' : State} {b : β} {R : CompilerM.State → CompilerM.State → Prop}
    (hf : ∀ r : Option (FunDecl .impure),
      r.get!.params = jpP s₀.lctx j → RunsTo s₀ (f r) ctx st b st' R)
    : RunsTo s₀ ((findFunDecl? j : RcM (Option (FunDecl .impure))) >>= f) ctx st b st' R := by
  intro c s hs
  have ht : ⦃fun ctx' st' c' s' => ctx' = ctx ∧ st' = st ∧ c' = c ∧ s' = s⦄
      (findFunDecl? j : RcM (Option (FunDecl .impure)))
      ⦃
        fun r ctx' st' c' s' => r = (s.lctx.funDecls .impure)[j]? ∧ st' = st ∧ s' = s;
        fun _ => False
      ⦄ := by
    vcgen
    all_goals simp_all
  have h1 := RcM.triple_iff.1 ht ctx st c s ⟨rfl, rfl, rfl, rfl⟩
  have h2 : ((s.lctx.funDecls .impure)[j]?).get!.params = jpP s₀.lctx j := by rw [← hs.jpP]; rfl
  obtain ⟨s', hf', hs', hr⟩ := hf _ h2 c s hs
  refine ⟨s', ?_, hs', hr⟩
  have hx'
      : StateT.run
          (ReaderT.run
            (StateT.run (ReaderT.run (findFunDecl? j : RcM (Option (FunDecl .impure))) ctx) st) c)
          s
        = Except.ok (((s.lctx.funDecls .impure)[j]?, st), s) := by
    revert h1
    split
    · rename_i heq; intro ⟨h1, h2, h3⟩; subst h1 h2 h3; exact heq
    · intro h; exact h.elim
  show StateT.run (ReaderT.run (StateT.run (ReaderT.run (_ >>= f) ctx) st) c) s = _
  simp only [ReaderT.run_bind, StateT.run_bind, hx']
  exact hf'

theorem runs_updateValue
    (decl : FunDecl .impure)
    (v : Code .impure)
    (h : ∃ d, (s₀.lctx.funDecls .impure)[decl.fvarId]? = some d ∧ d.params = decl.params)
    (ctx : Context) (st : State)
    : RunsTo s₀ (decl.updateValue v : RcM (FunDecl .impure)) ctx st
      ⟨decl.fvarId, decl.binderName, decl.params, decl.type, v⟩ st
      (fun s s' =>
        s' = { s with lctx := s.lctx.addFunDecl ⟨decl.fvarId, decl.binderName, decl.params, decl.type, v⟩ }) := by
  intro c s hs
  obtain ⟨d, hd, hp⟩ := h
  have h2 := hs.2.1 decl.fvarId
  rw [hd] at h2
  obtain ⟨d', hd', hp'⟩
      : ∃ d', (s.lctx.funDecls .impure)[decl.fvarId]? = some d' ∧ d'.params = d.params := by
    cases h3 : (s.lctx.funDecls .impure)[decl.fvarId]? <;> simp_all
  refine ⟨_, rfl, hs.trans (SRel.addFunDecl s _ d' hd' (hp'.trans hp)), rfl⟩

/-- Local-context postcondition for `Code.explicitRc`. -/
def CodeOut (code r : Code .impure) (s s' : CompilerM.State) : Prop :=
  (∀ x, x ∉ Sem.Code.binders code →
    (s'.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]? ∧
    (s'.lctx.funDecls .impure)[x]? = (s.lctx.funDecls .impure)[x]?)
  ∧ s'.lctx.params .impure = s.lctx.params .impure
  ∧ Sem.Code.binders r = Sem.Code.binders code
  ∧ ((Sem.Code.binders code).Nodup → Sem.Code.InLCtx s.lctx code → Sem.Code.InLCtx s'.lctx r)

/-- Local-context postcondition for `Alts` in `Code.explicitRc`. -/
def AltsOut (alts alts' : List (Alt .impure)) (s s' : CompilerM.State) : Prop :=
  (∀ x, x ∉ Sem.Alts.binders alts →
    (s'.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]? ∧
    (s'.lctx.funDecls .impure)[x]? = (s.lctx.funDecls .impure)[x]?)
  ∧ s'.lctx.params .impure = s.lctx.params .impure
  ∧ Sem.Alts.binders alts' = Sem.Alts.binders alts
  ∧ ((Sem.Alts.binders alts).Nodup → Sem.Alts.InLCtx s.lctx alts → Sem.Alts.InLCtx s'.lctx alts')

theorem CodeOut.of_prefix {ctx PI PD} {code r : Code .impure} {s : CompilerM.State}
    (h : Code.RcPrefix ctx PI PD code r) : CodeOut code r s s :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, h.binders, fun _ hin => h.inLCtx hin⟩

theorem RunsTo.list_mapM_alts
    (alts : List (Alt .impure)) (f : Alt .impure → RcM (Alt .impure × LiveVars))
    (g : Alt .impure → Alt .impure × LiveVars)
    (hf : ∀ a ∈ alts, RunsTo s₀ (f a) ctx st (g a) st (CodeOut a.getCode (g a).1.getCode))
    : RunsTo s₀ (alts.mapM f) ctx st (alts.map g) st
      (AltsOut alts (alts.map fun a => (g a).1)) := by
  induction alts with
  | nil =>
    exact (RunsTo.pure _).mono fun s _ h => by
      subst h; exact ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, fun _ _ => trivial⟩
  | cons a alts ih =>
    rw [List.mapM_cons]
    refine RunsTo.bind (hf a (by simp))
      (RunsTo.bind (ih fun b hb => hf b (by simp [hb])) (RunsTo.pure _)
        (fun _ _ _ h1 h2 => h2 ▸ h1))
      ?_
    intro s s₁ s₂ ⟨hfr₁, hpar₁, hbin₁, hin₁⟩ ⟨hfr₂, hpar₂, hbin₂, hin₂⟩
    refine ⟨fun x hx => ?_, hpar₂.trans hpar₁, ?_, fun hnd hin => ?_⟩
    · simp only [Sem.Alts.binders_cons, List.mem_append, not_or] at hx
      exact ⟨(hfr₂ x hx.2).1.trans (hfr₁ x hx.1).1, (hfr₂ x hx.2).2.trans (hfr₁ x hx.1).2⟩
    · simp only [List.map_cons, Sem.Alts.binders_cons, hbin₁, hbin₂]
    · rw [Sem.Alts.binders_cons, List.nodup_append] at hnd
      simp only [List.map_cons, Sem.Alts.InLCtx, Sem.Alts.all_cons] at hin ⊢
      have ha' := hin₁ hnd.1 hin.1
      have hdisj : ∀ x ∈ Sem.Code.binders (g a).1.getCode, x ∉ Sem.Alts.binders alts := fun x hx h =>
        hnd.2.2 x (hbin₁ ▸ hx) x h rfl
      refine ⟨Sem.Code.InLCtx.congr _ (fun x hx => ?_) ha', hin₂ hnd.2.1 ?_⟩
      · exact ⟨(hfr₂ x (hdisj x hx)).1, (hfr₂ x (hdisj x hx)).2, by rw [hpar₂]⟩
      · refine Sem.Alts.InLCtx.congr _ (fun x hx => ?_) hin.2
        have hna : x ∉ Sem.Code.binders a.getCode := fun h => hnd.2.2 x h x hx rfl
        exact ⟨(hfr₁ x hna).1, (hfr₁ x hna).2, by rw [hpar₁]⟩

theorem RunsTo.array_mapM_alts
    (alts : Array (Alt .impure)) (f : Alt .impure → RcM (Alt .impure × LiveVars))
    (g : Alt .impure → Alt .impure × LiveVars)
    (hf : ∀ a ∈ alts, RunsTo s₀ (f a) ctx st (g a) st (CodeOut a.getCode (g a).1.getCode))
    : RunsTo s₀ (alts.mapM f) ctx st (alts.map g) st
      (AltsOut alts.toList (alts.toList.map fun a => (g a).1)) := by
  rcases alts with ⟨l⟩
  rw [List.mapM_toArray]
  simp only [List.map_toArray]
  rw [← bind_pure_comp]
  refine RunsTo.bind (RunsTo.list_mapM_alts l f g fun a ha => hf a (by simpa using ha))
    (RunsTo.pure _) (fun _ _ _ h1 h2 => h2 ▸ h1)

theorem Alts.rcSupported_mem
    {alts : List (Alt .impure)} (h : Alts.RcSupported alts) {a : Alt .impure} (ha : a ∈ alts)
    : Code.RcSupported a.getCode := by
  induction alts with
  | nil => cases ha
  | cons b alts ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · cases a <;> simp_all [Alts.RcSupported, Alt.getCode]
    · cases b <;> simp_all [Alts.RcSupported]

theorem alts_prolog_out {ctx : Context} {d : FVarId} {L : LiveVars}
    : ∀ (ps : List (Alt .impure × LiveVars)) (s : CompilerM.State),
      (Sem.Alts.InLCtx s.lctx (ps.map Prod.fst) →
        Sem.Alts.InLCtx s.lctx (ps.map fun (alt, altL) =>
          alt.updateCode (addPrologF (altCtx ctx d alt) L altL alt.getCode)))
      ∧ Sem.Alts.binders (ps.map fun (alt, altL) =>
          alt.updateCode (addPrologF (altCtx ctx d alt) L altL alt.getCode))
        = Sem.Alts.binders (ps.map Prod.fst)
  | [], _ => ⟨fun _ => trivial, rfl⟩
  | (a, altL) :: ps, s => by
    obtain ⟨ih₁, ih₂⟩ := alts_prolog_out ps s
    refine ⟨fun hin => ?_, ?_⟩
    · simp only [List.map_cons, Sem.Alts.InLCtx, Sem.Alts.all_cons] at hin ⊢
      refine ⟨?_, ih₁ hin.2⟩
      cases a with
      | ctorAlt i k h =>
        simp only [Alt.updateCode_eq, Ref.Alt.updateCode, Alt.getCode] at hin ⊢
        exact (rcPrefix_addPrologF ..).inLCtx hin.1
      | default k =>
        simp only [Alt.updateCode_eq, Ref.Alt.updateCode, Alt.getCode] at hin ⊢
        exact (rcPrefix_addPrologF ..).inLCtx hin.1
      | alt _ _ _ h => nomatch h
    · simp only [List.map_cons, Sem.Alts.binders_cons, ih₂]
      congr 1
      cases a with
      | ctorAlt i k h =>
        simp only [Alt.updateCode_eq, Ref.Alt.updateCode, Alt.getCode]
        exact (rcPrefix_addPrologF ..).binders
      | default k =>
        simp only [Alt.updateCode_eq, Ref.Alt.updateCode, Alt.getCode]
        exact (rcPrefix_addPrologF ..).binders
      | alt _ _ _ h => nomatch h

theorem code_runs
    (s₀ : CompilerM.State) (code : Code .impure)
    (hsup : Code.RcSupported code) (hjps : Sem.Code.JpsInLCtx s₀.lctx code)
    (ctx : Context) (st : State)
    : RunsTo s₀ code.explicitRc ctx st (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) ctx code).1
      ⟨(codeF (sigP s₀.impureSigs) (jpP s₀.lctx) ctx code).2⟩
      (CodeOut code (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) ctx code).1) := by
  match code with
  | .let decl k =>
    rw [Code.explicitRc, codeF]
    unfold withLetDecl
    apply RunsTo.withReader
    refine RunsTo.bind (code_runs s₀ k hsup.2 hjps.2 (letCtx ctx decl) st)
      (runs_letDecl _ decl _ ⟨_, _, rfl⟩ hsup.1 _ _) ?_
    intro s s₁ s₂ ⟨hfr, hpar, hbin, hink⟩ hs₂
    subst hs₂
    dsimp only
    obtain ⟨k'', hk₁, hk₂⟩ :=
      rcPrefix_letCodeF (sigP s₀.impureSigs) (letCtx ctx decl)
        (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (letCtx ctx decl) k).2 decl
        (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (letCtx ctx decl) k).1
    have hls : ∀ y, y ≠ decl.fvarId →
        ((letState (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (letCtx ctx decl) k).2 decl s₁).lctx.letDecls .impure)[y]?
          = (s₁.lctx.letDecls .impure)[y]? := by
      intro y hy; unfold letState; split
      · exact Std.HashMap.getElem?_insert_of_ne _ _ (Ne.symm hy)
      · rfl
    have hfs : (letState (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (letCtx ctx decl) k).2 decl s₁).lctx.funDecls .impure
        = s₁.lctx.funDecls .impure := by
      unfold letState; split <;> rfl
    have hps : (letState (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (letCtx ctx decl) k).2 decl s₁).lctx.params .impure
        = s₁.lctx.params .impure := by
      unfold letState; split <;> rfl
    refine ⟨fun x hx => ?_, hps.trans hpar, ?_, fun hnd hin => ?_⟩
    · simp only [Sem.Code.binders, List.mem_cons, not_or] at hx
      exact ⟨(hls x hx.1).trans (hfr x hx.2).1, by rw [hfs, (hfr x hx.2).2]⟩
    · simp only [hk₂.binders, Sem.Code.binders, letOut, hk₁.binders, hbin]
    · simp only [Sem.Code.binders, List.nodup_cons] at hnd
      have hink' := hink hnd.2 hin.2
      refine hk₂.inLCtx ⟨?_, hk₁.inLCtx (Sem.Code.InLCtx.congr _ (fun x hx => ?_) hink')⟩
      · simp only [Sem.Code.HeadInLCtx]
        unfold letState
        split
        · simp [letOut]
        · rename_i hnf
          simp only [letOut]
          rw [(hfr _ hnd.1).1, hin.1]
          congr 1
          simp only [borrowedValue]
          split
          · rename_i f args h; exact (hnf _ _ _ h).elim
          · rfl
      · have hne : x ≠ decl.fvarId := fun h => hnd.1 (h ▸ hbin ▸ hx)
        exact ⟨hls x hne, by rw [hfs], by rw [hps]⟩
  | .jp ⟨j, bn, ps, ty, b⟩ k =>
    rw [Code.explicitRc, codeF]
    refine RunsTo.bind
      (R₁ := fun s s₂ => ∃ s₁,
        CodeOut b (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (paramsCtx ctx ps) b).1 s s₁ ∧
        s₂ = { s₁ with lctx := s₁.lctx.addFunDecl ⟨j, bn, ps, ty,
          (addDecForDeadParamsF (paramsCtx ctx ps) ps
            (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (paramsCtx ctx ps) b).1
            (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (paramsCtx ctx ps) b).2).1⟩ })
      (RunsTo.withReader (RunsTo.withCollectLiveVars (RunsTo.bind
        (code_runs s₀ b hsup.1 hjps.2.1 _ _)
        (RunsTo.step (fun _ _ => addDecForDeadParams_spec _ _)
          (runs_updateValue _ _ hjps.1 _ _))
        (fun _ s₁ _ h1 h2 => ⟨s₁, h1, h2⟩))))
      (RunsTo.withReader (RunsTo.bind (code_runs s₀ k hsup.2 hjps.2.2 _ st)
        ((RunsTo.pure _).congr (by simp only [Code.updateFun!_eq, Ref.Code.updateFun]; rfl) rfl)
        (fun _ _ _ h1 h2 => h2 ▸ h1)))
      ?_
    intro s s₂ s₃ ⟨s₁, ⟨hfrb, hparb, hbinb, hinb⟩, hs₂⟩ ⟨hfrk, hpark, hbink, hink⟩
    subst hs₂
    have hpre := rcPrefix_addDecForDeadParamsF (paramsCtx ctx ps) ps
      (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (paramsCtx ctx ps) b).1
      (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (paramsCtx ctx ps) b).2
    have hmid : ∀ x, x ≠ j →
        ((s₁.lctx.addFunDecl ⟨j, bn, ps, ty,
          (addDecForDeadParamsF (paramsCtx ctx ps) ps
            (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (paramsCtx ctx ps) b).1
            (codeF (sigP s₀.impureSigs) (jpP s₀.lctx) (paramsCtx ctx ps) b).2).1⟩).funDecls .impure)[x]?
          = (s₁.lctx.funDecls .impure)[x]? := fun x hx =>
      Std.HashMap.getElem?_insert_of_ne _ _ (Ne.symm hx)
    have hpar : s₃.lctx.params .impure = s.lctx.params .impure := hpark.trans hparb
    refine ⟨fun x hx => ?_, hpar, ?_, fun hnd hin => ?_⟩
    · have hxb : x ∉ Sem.Code.binders b := fun h => hx (by simp [Sem.Code.binders, h])
      have hxk : x ∉ Sem.Code.binders k := fun h => hx (by simp [Sem.Code.binders, h])
      have hxj : x ≠ j := fun h => hx (by simp [Sem.Code.binders, h])
      exact ⟨(hfrk x hxk).1.trans (hfrb x hxb).1,
        (hfrk x hxk).2.trans ((hmid x hxj).trans (hfrb x hxb).2)⟩
    · dsimp only
      simp only [FunDecl.fvarId, FunDecl.params, FunDecl.value, Sem.Code.binders, hpre.binders, hbinb]
      exact congrArg _ hbink
    · simp only [Sem.Code.binders] at hnd
      have hnd1 := List.nodup_cons.1 hnd
      have hnd2 := List.nodup_append.1 hnd1.2
      have hnd3 := List.nodup_append.1 hnd2.1
      have hjb : j ∉ Sem.Code.binders b := fun h => hnd1.1 (by simp [h])
      have hjk : j ∉ Sem.Code.binders k := fun h => hnd1.1 (by simp [h])
      have hbk : ∀ x ∈ Sem.Code.binders b, x ∉ Sem.Code.binders k := fun x hx h =>
        hnd2.2.2 x (List.mem_append_right _ hx) x h rfl
      have hpb : ∀ p ∈ ps.toList, p.fvarId ∉ Sem.Code.binders b := fun p hp h =>
        hnd3.2.2 _ (List.mem_map_of_mem hp) _ h rfl
      have hpk : ∀ p ∈ ps.toList, p.fvarId ∉ Sem.Code.binders k := fun p hp h =>
        hnd2.2.2 _ (List.mem_append_left _ (List.mem_map_of_mem hp)) _ h rfl
      have hinb' := hinb hnd3.2.1 hin.2.1
      have hink' : Sem.Code.InLCtx s₃.lctx _ := hink hnd2.2.1 (Sem.Code.InLCtx.congr k (fun x hx => by
        have hxj : x ≠ j := fun h => hjk (h ▸ hx)
        have hxb : x ∉ Sem.Code.binders b := fun h => hbk x h hx
        exact ⟨(hfrb x hxb).1, (hmid x hxj).trans (hfrb x hxb).2, by
          show (s₁.lctx.params .impure)[x]? = _; rw [hparb]⟩) hin.2.2)
      dsimp only
      simp only [FunDecl.fvarId, FunDecl.binderName, FunDecl.params, FunDecl.type, FunDecl.value,
        Sem.Code.inLCtx_jp]
      refine ⟨?_, fun p hp => ?_, hpre.inLCtx ?_, hink'⟩
      · rw [(hfrk j hjk).2]; simp [LCtx.addFunDecl, LCtx.funDecls, FunDecl.fvarId]
      · rw [hpar, (hfrk _ (hpk p hp)).1]
        change (s.lctx.params .impure)[p.fvarId]? = some p ∧ (s₁.lctx.letDecls .impure)[p.fvarId]? = none
        rw [(hfrb _ (hpb p hp)).1]
        exact hin.1.2 p hp
      · refine Sem.Code.InLCtx.congr _ (fun x hx => ?_) hinb'
        rw [hbinb] at hx
        have hxj : x ≠ j := fun h => hjb (h ▸ hx)
        exact ⟨(hfrk x (hbk x hx)).1, (hfrk x (hbk x hx)).2.trans (hmid x hxj), by rw [hpark]; rfl⟩
  | .jmp j args =>
    rw [Code.explicitRc, codeF]
    refine RunsTo.step (fun _ _ => getJpLiveVars_spec _) ?_
    refine RunsTo.step (fun _ _ => addBorrows_spec _) ?_
    refine RunsTo.bind (RunsTo.of_pure fun _ _ => rfl) ?_ (fun _ _ _ h1 h2 => h1 ▸ h2)
    refine runs_findFunDecl_bind j _ fun r hr => ?_
    refine RunsTo.step (fun _ _ => addIncBeforeAux_spec _ _ _) ?_
    refine RunsTo.step (fun _ _ => useArgs_spec _) ?_
    simp only [hr]
    exact (RunsTo.pure _).mono fun _ _ h => h ▸ CodeOut.of_prefix (rcPrefix_addIncBeforeF ..)
  | .return x =>
    rw [Code.explicitRc, codeF]
    refine RunsTo.step (fun _ _ => setRetLiveVars_spec) ?_
    refine RunsTo.step (fun _ _ => getVarInfo_spec _) ?_
    refine RunsTo.step (fun _ _ => useVar_spec _ _) ?_
    refine RunsTo.step (fun _ _ => isBorrowed_spec _) ?_
    have hret : ∀ s, CodeOut (.return x)
        (if ((ctx.varMap.get! x).isPossibleRef &&
            (useVarF ctx x (fun _ => true) (addBorrowsF ctx {})).borrows.contains x) = true
          then addIncF ctx x (.return x) else .return x) s s := fun s => by
      split
      · exact CodeOut.of_prefix (rcPrefix_addIncF (PI := fun _ => True) (PD := fun _ => False) trivial _ _)
      · exact CodeOut.of_prefix (Code.RcPrefix.refl (ctx := ctx) (PI := fun _ => True) (PD := fun _ => False) _)
    split
    · exact ((RunsTo.of_triple (fun _ _ => addInc_spec _ _ _) _ _).congr (by simp_all) rfl).mono
        fun _ _ h => h ▸ hret _
    · exact ((RunsTo.pure _).congr (by simp_all) rfl).mono
        fun _ _ h => h ▸ hret _
  | .uset x _ _ k _ | .sset x _ _ _ _ k _ =>
    rw [Code.explicitRc, codeF]
    refine RunsTo.bind (code_runs s₀ k hsup hjps.2 _ _)
      (RunsTo.step (fun _ _ => useVar_spec _ _)
        ((RunsTo.pure _).congr (by simp [Code.updateCont!_eq, Ref.Code.updateCont]) rfl))
      ?_
    intro s s₁ s₂ ⟨hfr, hpar, hbin, hink⟩ hs₂
    subst hs₂
    exact ⟨hfr, hpar, by simp only [Sem.Code.binders, hbin],
      fun hnd hin => ⟨trivial, hink hnd hin.2⟩⟩
  | .unreach ty =>
    rw [Code.explicitRc, codeF]
    refine RunsTo.step (fun _ _ => setRetLiveVars_spec) ?_
    exact (RunsTo.pure _).mono
      fun _ _ h => h ▸ CodeOut.of_prefix (Code.RcPrefix.refl (ctx := ctx) (PI := fun _ => True) (PD := fun _ => True) _)
  | .cases ⟨tn, rt, d, alts⟩ =>
    rw [Code.explicitRc, codeF]
    refine RunsTo.bind (R₂ := fun s s' => s' = s) (RunsTo.array_mapM_alts alts _ ?g ?hg)
      (RunsTo.bind (RunsTo.of_pure fun _ _ => rfl)
        (RunsTo.step (fun _ _ => useVar_spec _ _)
          (RunsTo.bind (RunsTo.array_mapM _ _ ?g' ?hg')
            ((RunsTo.pure _).congr
              (by simp only [Code.updateAlts!_eq, Ref.Code.updateAlts, Cases.updateAlts]; rfl) rfl)
            (fun _ _ _ h1 h2 => h1 ▸ h2)))
        (fun _ _ _ h1 h2 => h1 ▸ h2))
      ?hR
    case hg =>
      intro a ha
      have hsa := Alts.rcSupported_mem hsup (Array.mem_toList_iff.2 ha)
      have hja := Sem.Alts.all_iff.1 hjps.2 a (Array.mem_toList_iff.2 ha)
      have hlt := Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) ha
      match a, hsa, hja, hlt with
      | .ctorAlt c k h, hsa, hja, hlt =>
        dsimp only
        refine RunsTo.withCollectLiveVars (st' := ⟨_⟩) ?_
        apply RunsTo.withReader
        refine RunsTo.bind (code_runs s₀ k hsa hja _ _)
          ((RunsTo.pure _).congr
            (by simp only [Alt.updateCode_eq, Ref.Alt.updateCode] <;> try rfl) rfl)
          (fun _ _ _ h1 h2 => h2 ▸ h1)
      | .default k, hsa, hja, hlt =>
        dsimp only
        refine RunsTo.withCollectLiveVars (st' := ⟨_⟩) ?_
        refine RunsTo.bind (code_runs s₀ k hsa hja _ _)
          ((RunsTo.pure _).congr
            (by simp only [Alt.updateCode_eq, Ref.Alt.updateCode] <;> try rfl) rfl)
          (fun _ _ _ h1 h2 => h2 ▸ h1)
    case hg' =>
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Array.mem_map.1 hp
      match a with
      | .ctorAlt c k h =>
        apply RunsTo.withReader
        refine RunsTo.step (fun _ _ => addPrologForAlt_spec _ _) ?_
        exact (RunsTo.pure _).congr
          (by simp only [Alt.updateCode_eq, Ref.Alt.updateCode] <;> try rfl) rfl
      | .default k =>
        refine RunsTo.step (fun _ _ => addPrologForAlt_spec _ _) ?_
        exact (RunsTo.pure _).congr
          (by simp only [Alt.updateCode_eq, Ref.Alt.updateCode] <;> try rfl) rfl
    case hR =>
      intro s s₁ s₂ ⟨hfr, hpar, hbin, hinalts⟩ hs₂
      subst hs₂
      refine ⟨hfr, hpar, ?_, fun hnd hin => ?_⟩
      · simp only [Sem.Code.binders, Array.toList_map]
        exact (alts_prolog_out _ s₂).2.trans
          (by simpa only [Array.toList_map, List.map_map, Function.comp_def, Cases.alts] using hbin)
      · simp only [Sem.Code.binders] at hnd
        rw [Sem.Code.inLCtx_cases]
        simp only [Cases.alts, Array.toList_map]
        refine (alts_prolog_out _ s₂).1 ?_
        simpa only [Array.toList_map, List.map_map, Function.comp_def, Cases.alts] using
          hinalts hnd hin.2
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. => exact hsup.elim
termination_by sizeOf code

/-! ## Declarations -/

/-- Local-context postcondition for `Decl.explicitRc`. -/
def DeclOut (decl d' : Decl .impure) (s s' : CompilerM.State) : Prop :=
  (∀ x, x ∉ Sem.Decl.vars decl →
    (s'.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]? ∧
    (s'.lctx.funDecls .impure)[x]? = (s.lctx.funDecls .impure)[x]?)
  ∧ s'.lctx.params .impure = s.lctx.params .impure
  ∧ Sem.Decl.vars d' = Sem.Decl.vars decl
  ∧ (Sem.Decl.UniqueBinders decl → Sem.Decl.InLCtx s.lctx decl → Sem.Decl.InLCtx s'.lctx d')

theorem decl_run
    (s₀ : CompilerM.State) (decl : Decl .impure)
    (hsup : ∀ code, decl.value = .code code → Code.RcSupported code)
    (hjps : Sem.Decl.JpsInLCtx s₀.lctx decl)
    (c : CompilerM.Context)
    (s : CompilerM.State) (hs : SRel s₀ s)
    : ∃ s',
      Decl.explicitRc decl c s = .ok (declF (sigP s₀.impureSigs) (jpP s₀.lctx) decl, s')
        ∧ SRel s₀ s' ∧ DeclOut decl (declF (sigP s₀.impureSigs) (jpP s₀.lctx) decl) s s' := by
  unfold Decl.explicitRc declF
  rcases hv : decl.value with code | e
  · have hj : Sem.Code.JpsInLCtx s₀.lctx code := hjps.code hv
    let ctx₀ := paramsCtx { resetTargets := collectResetTargets code } decl.params
    let r := codeF (sigP s₀.impureSigs) (jpP s₀.lctx) ctx₀ code
    have hr
        : RunsTo s₀ (Decl.explicitRc.go decl code) { resetTargets := collectResetTargets code } ⟨{}⟩
          (addDecForDeadParamsF ctx₀ decl.params r.1 r.2).1
          ⟨(addDecForDeadParamsF ctx₀ decl.params r.1 r.2).2⟩
          (CodeOut code r.1) := by
      unfold Decl.explicitRc.go withParams
      apply RunsTo.withReader
      refine RunsTo.bind (code_runs s₀ code (hsup code hv) hj _ _)
        (RunsTo.of_triple (fun _ _ => addDecForDeadParams_spec _ _) _ _)
        (fun _ _ _ h1 h2 => h2 ▸ h1)
    obtain ⟨s', h1, h2, hfr, hpar, hbin, hink⟩ := hr c s hs
    have hpre := rcPrefix_addDecForDeadParamsF ctx₀ decl.params r.1 r.2
    refine ⟨s', ?_, h2, ?_⟩
    · have h1'
          : StateT.run
              (ReaderT.run
                (StateT.run
                  (ReaderT.run (Decl.explicitRc.go decl code) {
                    resetTargets := collectResetTargets code
                  })
                  ⟨{}⟩)
                c)
              s
            = _ :=
        h1
      show StateT.run (ReaderT.run _ c) s = _
      simp only [DeclValue.mapCodeM_code, ReaderT.run_bind, StateT.run_bind, ReaderT.run_pure,
        StateT.run_pure, StateT.run'_eq, ReaderT.run_map, StateT.run_map, h1', DeclValue.mapCode]
      rfl
    · refine ⟨fun x hx => hfr x fun h => hx (by simp [Sem.Decl.vars, hv, h]), hpar, ?_,
        fun hu hin => ?_⟩
      · simp only [Sem.Decl.vars, Sem.Decl.paramIds, hv, DeclValue.mapCode]
        exact congrArg _ (hpre.binders.trans hbin)
      · unfold Sem.Decl.UniqueBinders at hu
        rw [hv] at hu
        have hnd := List.nodup_append.1 hu
        have hin' := (Sem.Decl.inLCtx_code hv).1 hin
        refine ⟨fun p hp => ?_, ?_⟩
        · have hpc : p.fvarId ∉ Sem.Code.binders code := fun h =>
            hnd.2.2 _ (List.mem_map_of_mem hp) _ h rfl
          rw [hpar, (hfr _ hpc).1]; exact hin'.1 p hp
        · exact (Sem.Decl.all_of_code (by simp [DeclValue.mapCode]; rfl)).2 (hpre.inLCtx (hink hnd.2.1 hin'.2))
  · refine ⟨s, ?_, hs, fun _ _ => ⟨rfl, rfl⟩, rfl, by simp [Sem.Decl.vars, Sem.Decl.paramIds, hv, DeclValue.mapCode],
      fun _ hin => ⟨hin.1, Sem.Decl.all_of_extern (e := e) (by simp [DeclValue.mapCode])⟩⟩
    show StateT.run (ReaderT.run _ c) s = _
    simp only [DeclValue.mapCodeM_extern, ReaderT.run_bind, StateT.run_bind, ReaderT.run_pure,
      StateT.run_pure, DeclValue.mapCode]
    rfl

theorem decls_run
    (s₀ : CompilerM.State) (decls : List (Decl .impure))
    (hsup : ∀ decl ∈ decls, ∀ code, decl.value = .code code → Code.RcSupported code)
    (hjps : ∀ decl ∈ decls, Sem.Decl.JpsInLCtx s₀.lctx decl)
    (c : CompilerM.Context)
    (s : CompilerM.State) (hs : SRel s₀ s)
    : ∃ s',
      StateT.run
            (ReaderT.run
              (decls.mapM fun decl => do checkSystem "LCNF compiler"; Decl.explicitRc decl) c)
            s
          = .ok (decls.map (declF (sigP s₀.impureSigs) (jpP s₀.lctx)), s')
        ∧ SRel s₀ s'
        ∧ (∀ x, (∀ d ∈ decls, x ∉ Sem.Decl.vars d) →
            (s'.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]? ∧
            (s'.lctx.funDecls .impure)[x]? = (s.lctx.funDecls .impure)[x]?)
        ∧ s'.lctx.params .impure = s.lctx.params .impure
        ∧ ((∀ d ∈ decls, Sem.Decl.UniqueBinders d)
            → (decls.map Sem.Decl.vars).Pairwise (fun xs ys => ∀ x ∈ xs, x ∉ ys)
            → (∀ d ∈ decls, Sem.Decl.InLCtx s.lctx d)
            → ∀ d' ∈ decls.map (declF (sigP s₀.impureSigs) (jpP s₀.lctx)),
                Sem.Decl.InLCtx s'.lctx d') := by
  induction decls generalizing s with
  | nil => exact ⟨s, rfl, hs, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ _ _ h => by cases h⟩
  | cons d ds ih =>
    obtain ⟨s₁, h1, hs₁, hfr₁, hpar₁, hvars₁, hin₁⟩ :=
      decl_run s₀ d (hsup d (by simp)) (hjps d (by simp)) c s hs
    obtain ⟨s₂, h2, hs₂, hfr₂, hpar₂, hin₂⟩ :=
      ih (fun d hd => hsup d (by simp [hd])) (fun d hd => hjps d (by simp [hd])) s₁ hs₁
    refine ⟨s₂, ?_, hs₂, fun x hx => ?_, hpar₂.trans hpar₁, fun hu hdisj hin d' hd' => ?_⟩
    · have h1'
          : StateT.run (ReaderT.run (Decl.explicitRc d) c) s
            = pure (declF (sigP s₀.impureSigs) (jpP s₀.lctx) d, s₁) :=
        h1
      have h2'
          : StateT.run
              (ReaderT.run (ds.mapM fun decl => do checkSystem "LCNF compiler"; Decl.explicitRc decl)
                c)
              s₁
            = pure (ds.map (declF (sigP s₀.impureSigs) (jpP s₀.lctx)), s₂) :=
        h2
      have hc : StateT.run (ReaderT.run (checkSystem "LCNF compiler") c) s = pure ((), s) := rfl
      simp only [List.mapM_cons, ReaderT.run_bind, StateT.run_bind, ReaderT.run_pure, StateT.run_pure,
        hc, pure_bind, h1', h2', List.map_cons]
      rfl
    · have h₂ := hfr₂ x fun e he => hx e (by simp [he])
      have h₁ := hfr₁ x (hx d (by simp))
      exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩
    · rw [List.map_cons, List.pairwise_cons] at hdisj
      rcases List.mem_cons.1 hd' with rfl | hd'
      · refine Sem.Decl.InLCtx.congr (hin₁ (hu d (by simp)) (hin d (by simp))) fun x hx => ?_
        rw [hvars₁] at hx
        have h' := hfr₂ x fun e he => hdisj.1 _ (List.mem_map_of_mem he) x hx
        exact ⟨h'.1, h'.2, by rw [hpar₂]⟩
      · refine hin₂ (fun e he => hu e (by simp [he])) hdisj.2 (fun e he => ?_) d' hd'
        refine Sem.Decl.InLCtx.congr (hin e (by simp [he])) fun x hx => ?_
        have h' := hfr₁ x fun h => hdisj.1 _ (List.mem_map_of_mem he) x h hx
        exact ⟨h'.1, h'.2, by rw [hpar₁]⟩

/-- `explicitRc` computes `declF`, keeps signatures/join points, and records outputs in `lctx`. -/
theorem explicitRc_run_lctx
    (decls : Array (Decl .impure))
    (c : CompilerM.Context)
    (s : CompilerM.State)
    (hsup : ∀ decl ∈ decls, ∀ code, decl.value = .code code → Code.RcSupported code)
    (hjps : ∀ decl ∈ decls, Sem.Decl.JpsInLCtx s.lctx decl)
    : ∃ s',
      explicitRc.run decls c s = .ok (decls.map (declF (sigP s.impureSigs) (jpP s.lctx)), s')
        ∧ SRel s s'
        ∧ ((∀ d ∈ decls, Sem.Decl.UniqueBinders d)
            → (decls.toList.map Sem.Decl.vars).Pairwise (fun xs ys => ∀ x ∈ xs, x ∉ ys)
            → (∀ d ∈ decls, Sem.Decl.InLCtx s.lctx d)
            → ∀ d' ∈ decls.map (declF (sigP s.impureSigs) (jpP s.lctx)),
                Sem.Decl.InLCtx s'.lctx d') := by
  rcases decls with ⟨l⟩
  obtain ⟨s', h, hs', -, -, hout⟩ :=
    decls_run s l
      (fun d hd => hsup d (by simpa using hd))
      (fun d hd => hjps d (by simpa using hd))
      c s (SRel.refl s)
  refine ⟨s', ?_, hs', fun hu hdisj hin d' hd' =>
    hout (fun d hd => hu d (by simpa using hd)) hdisj (fun d hd => hin d (by simpa using hd)) d'
      (by simpa [Array.mem_def, Array.toList_map] using hd')⟩
  show StateT.run (ReaderT.run (Array.mapM _ ⟨l⟩) c) s = _
  rw [List.mapM_toArray]
  simp only [ReaderT.run_map, StateT.run_map, h]
  simp only [Functor.map, Except.map]
  congr 2
  apply Array.ext'
  exact (Array.toList_map (α := Decl .impure) (β := Decl .impure)
    (f := declF (sigP s.impureSigs) (jpP s.lctx)) (xs := ⟨l⟩)).symm

/-- `explicitRc` computes `declF` on each declaration and keeps the signatures and join points. -/
theorem explicitRc_run
    (decls : Array (Decl .impure))
    (c : CompilerM.Context)
    (s : CompilerM.State)
    (hsup : ∀ decl ∈ decls, ∀ code, decl.value = .code code → Code.RcSupported code)
    (hjps : ∀ decl ∈ decls, Sem.Decl.JpsInLCtx s.lctx decl)
    : ∃ s',
      explicitRc.run decls c s = .ok (decls.map (declF (sigP s.impureSigs) (jpP s.lctx)), s')
        ∧ SRel s s' :=
  let ⟨s', h1, h2, _⟩ := explicitRc_run_lctx decls c s hsup hjps
  ⟨s', h1, h2⟩

end Lean.Compiler.LCNF.ExplicitRcModel
