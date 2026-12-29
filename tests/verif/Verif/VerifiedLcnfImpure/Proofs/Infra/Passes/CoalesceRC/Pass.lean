module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Exchange
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.StateT
public import Verif.VerifiedLcnfImpure.Base.Axioms
import all Lean.Compiler.LCNF.Basic
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
Factorization of the monadic `coalesceRC` pass (`Passes/CoalesceRC.lean`):
running `coalesceRC` is monadically identical to first performing pure `inc`/`dec` coalescing
(`CoalSpec.Decl.coal`) and then running the bottom-up array-exchange stage (`CoalSpec.exchDecls`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open CoalSpec CoalesceRC

/-- The local state of the pass in terms of functions. -/
def StRel (I A D : FVarId → Nat) (P : FVarId → Bool) (st : CoalesceRC.State) : Prop :=
  (∀ x, st.incTotal.getD x 0 = I x) ∧ (∀ x, st.incAccum.getD x 0 = A x)
    ∧ (∀ x, st.decTotal.getD x 0 = D x) ∧ (∀ x, st.decPlaced.contains x = P x)

theorem getD_alter_add (m : Std.HashMap FVarId Nat) (x y : FVarId) (n : Nat)
    : (m.alter x fun v? => some (v?.getD 0 + n)).getD y 0
      = if y = x then m.getD x 0 + n else m.getD y 0 := by
  rw [Std.HashMap.getD_alter]
  by_cases h : y = x
  · subst h; simp [Std.HashMap.getD_eq_getD_getElem?]
  · simp [beq_iff_eq, Ne.symm h, h]

theorem getElem!_nat (m : Std.HashMap FVarId Nat) (x : FVarId) : m[x]! = m.getD x 0 :=
  Std.HashMap.getElem!_eq_getD_default

theorem decsB_of_hasDecB {x : FVarId}
    : ∀ {c : Code .impure}, Code.hasDecB x c = false → Code.decsB x c = 0
  | .inc .., h
  | .let .., h
  | .jp .., h
  | .del .., h
  | .oset .., h
  | .uset .., h
  | .sset .., h
  | .setTag .., h => by
    simp only [Code.hasDecB, Code.decsB] at h ⊢; exact decsB_of_hasDecB h
  | .dec y .., h => by
    simp only [Code.hasDecB, Code.decsB, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    simp [h.1, decsB_of_hasDecB h.2]
  | .cases .., _
  | .return .., _
  | .jmp .., _
  | .unreach .., _
  | .fun .., _ =>
    rfl

theorem fbeq (a b : FVarId) : (a == b) = decide (a = b) := by by_cases h : a = b <;> simp [h]

abbrev CoalGoEq (c : Code .impure) : Prop :=
  ∀ I D st, StRel I (fun _ => 0) D (fun _ => false) st →
  ∀ ctx s,
    ∃ r st' s',
      Code.coalesceRC.go c st ctx s = .ok ((r, st'), s') ∧
      Code.exch (Code.coal I D c) ctx s = .ok (r, s') ∧
      StRel
        (fun x => I x + Code.incsB x c)
        (fun x => Code.incsB x c)
        (fun x => D x + Code.decsB x c)
        (fun x => Code.hasDecB x c)
        st'

abbrev CoalCodeEq (c : Code .impure) : Prop :=
  ∀ ctx s,
    ∃ r s',
      Code.coalesceRC c ctx s = .ok (r, s') ∧
      Code.exch (Code.coal (fun _ => 0) (fun _ => 0) c) ctx s = .ok (r, s')

private theorem stRel_empty :
    StRel (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => false) ({} : CoalesceRC.State) := by
  simp [StRel]

theorem go_inc_eq
    {x : FVarId} {n : Nat} {chk p : Bool} {k : Code .impure} {h : Purity.impure = .impure}
    (ih : CoalGoEq k) : CoalGoEq (.inc x n chk p k h) := by
  intro I D st hst ctx s
  let st₁ : CoalesceRC.State :=
    { st with incTotal := st.incTotal.alter x (fun v? => some (v?.getD 0 + n)) }
  have hst₁ : StRel (upd I x n) (fun _ => 0) D (fun _ => false) st₁ := by
    refine ⟨fun y => ?_, hst.2.1, hst.2.2.1, hst.2.2.2⟩
    simp only [st₁, getD_alter_add, upd, hst.1]
  obtain ⟨r, st₂, s₂, hgo, hexch, hst₂⟩ := ih (upd I x n) D st₁ hst₁ ctx s
  let st₃ : CoalesceRC.State :=
    { st₂ with incAccum := st₂.incAccum.alter x (fun v? => some (v?.getD 0 + n)) }
  have hst₃ : StRel
      (fun y => I y + Code.incsB y (.inc x n chk p k h))
      (fun y => Code.incsB y (.inc x n chk p k h))
      (fun y => D y + Code.decsB y (.inc x n chk p k h))
      (fun y => Code.hasDecB y (.inc x n chk p k h)) st₃ := by
    refine ⟨fun y => ?_, fun y => ?_, hst₂.2.2.1, hst₂.2.2.2⟩
    · simp only [st₃, hst₂.1, upd, Code.incsB]
      by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy, Ne.symm hy]
    · simp only [st₃, getD_alter_add, hst₂.2.1, Code.incsB]
      by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy, Ne.symm hy]
  have hacc : st₃.incAccum[x]! = n + Code.incsB x k := by
    rw [getElem!_nat, hst₃.2.1]; simp [Code.incsB]
  have htot : st₃.incTotal[x]! = I x + n + Code.incsB x k := by
    rw [getElem!_nat, hst₃.1]; simp [Code.incsB]; omega
  have hgo_unfold : Code.coalesceRC.go (.inc x n chk p k h) st ctx s =
      .ok ((if st₃.incAccum[x]! == st₃.incTotal[x]! then
              .inc x st₃.incTotal[x]! chk p r
            else r, st₃), s₂) := by
    unfold Code.coalesceRC.go
    simp only [bind, StateT.bind, ReaderT.bind, Except.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, ReaderT.pure, Except.pure]
    have hgo' : Code.coalesceRC.go k
        { incTotal := st.incTotal.alter x (fun v? => some (v?.getD 0 + n)),
          decTotal := st.decTotal, incAccum := st.incAccum, decPlaced := st.decPlaced }
        ctx s = Except.ok ((r, st₂), s₂) := hgo
    rw [hgo']
    dsimp only
    split <;> rfl
  rw [hgo_unfold, hacc, htot]
  unfold Code.coal
  by_cases hI : I x = 0
  · refine ⟨.inc x (n + Code.incsB x k) chk p r, st₃, s₂, ?_, ?_, hst₃⟩
    · simp [hI]
    · simp only [hI, ↓reduceIte]
      unfold Code.exch
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure]
      rw [hexch]
      simp [Ref.Code.updateCont]
  · have hcond : (n + Code.incsB x k == I x + n + Code.incsB x k) = false := by
      simp [beq_eq_false_iff_ne]; omega
    refine ⟨r, st₃, s₂, ?_, ?_, hst₃⟩
    · simp [hcond]
    · simp only [hI, ↓reduceIte]; exact hexch

theorem go_dec_eq
    {x : FVarId} {n : Nat} {chk p : Bool} {o : Option Nat} {k : Code .impure}
    {h : Purity.impure = .impure} (ih : CoalGoEq k) : CoalGoEq (.dec x n chk p o k h) := by
  intro I D st hst ctx s
  let st₁ : CoalesceRC.State :=
    { st with decTotal := st.decTotal.alter x (fun v? => some (v?.getD 0 + n)) }
  have hst₁ : StRel I (fun _ => 0) (upd D x n) (fun _ => false) st₁ := by
    refine ⟨hst.1, hst.2.1, fun y => ?_, hst.2.2.2⟩
    simp only [st₁, getD_alter_add, upd, hst.2.2.1]
  obtain ⟨r, st₂, s₂, hgo, hexch, hst₂⟩ := ih I (upd D x n) st₁ hst₁ ctx s
  have hgo_unfold : Code.coalesceRC.go (.dec x n chk p o k h) st ctx s =
      if !st₂.decPlaced.contains x then
        .ok ((.dec x st₂.decTotal[x]! chk p o r,
          { st₂ with decPlaced := st₂.decPlaced.insert x }), s₂)
      else
        .ok ((r, st₂), s₂) := by
    unfold Code.coalesceRC.go
    simp only [bind, StateT.bind, ReaderT.bind, Except.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, ReaderT.pure, Except.pure]
    have hgo' : Code.coalesceRC.go k
        { incTotal := st.incTotal,
          decTotal := st.decTotal.alter x (fun v? => some (v?.getD 0 + n)),
          incAccum := st.incAccum, decPlaced := st.decPlaced }
        ctx s = Except.ok ((r, st₂), s₂) := hgo
    rw [hgo']
    dsimp only
    split <;> rfl
  rw [hgo_unfold, hst₂.2.2.2]
  unfold Code.coal
  cases hhd : Code.hasDecB x k
  · simp only [↓reduceIte, Bool.false_eq_true]
    have hdecs0 : Code.decsB x k = 0 := decsB_of_hasDecB hhd
    have hdt : st₂.decTotal[x]! = D x + n := by
      rw [getElem!_nat, hst₂.2.2.1]; simp [upd, hdecs0]
    refine ⟨.dec x (D x + n) chk p o r, { st₂ with decPlaced := st₂.decPlaced.insert x }, s₂,
      by simp [hhd, hdt], ?_, ?_⟩
    · unfold Code.exch
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure]
      rw [hexch]
      simp [Ref.Code.updateCont]
    · refine ⟨hst₂.1, hst₂.2.1, fun y => ?_, fun y => ?_⟩
      · simp only [hst₂.2.2.1, upd, Code.decsB]
        by_cases hy : y = x
        · subst hy; simp; omega
        · simp [hy, Ne.symm hy]
      · simp only [Std.HashSet.contains_insert, hst₂.2.2.2, Code.hasDecB, fbeq]
  · simp only [↓reduceIte]
    refine ⟨r, st₂, s₂, by simp [hhd], hexch, ?_⟩
    refine ⟨hst₂.1, hst₂.2.1, fun y => ?_, fun y => ?_⟩
    · simp only [hst₂.2.2.1, upd, Code.decsB]
      by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy, Ne.symm hy]
    · simp only [hst₂.2.2.2, Code.hasDecB]
      by_cases hy : y = x
      · subst hy; simp [hhd]
      · simp [Ne.symm hy]

theorem go_let_eq {decl : LetDecl .impure} {k : Code .impure} (ih : CoalGoEq k) :
    CoalGoEq (.let decl k) := by
  intro I D st hst ctx s
  obtain ⟨k', st₁, s₁, hgo, hexch, hst₁⟩ := ih I D st hst ctx s
  have hgo_unfold : Code.coalesceRC.go (.let decl k) st ctx s =
      match coalesceArrayExchange? decl k' with
      | some action =>
        match action ctx s₁ with
        | .ok (r, s₂) => .ok ((r, st₁), s₂)
        | .error e => .error e
      | none => .ok (((Code.let decl k).updateCont! k', st₁), s₁) := by
    unfold Code.coalesceRC.go
    simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure,
      liftM, monadLift, MonadLift.monadLift]
    rw [hgo]
    dsimp only
    cases coalesceArrayExchange? decl k' with
    | none => rfl
    | some action =>
      dsimp only
      unfold StateT.lift
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure]
      cases action ctx s₁ <;> rfl
  have hexch_unfold : Code.exch (Code.coal I D (.let decl k)) ctx s =
      match coalesceArrayExchange? decl k' with
      | some action => action ctx s₁
      | none => .ok ((Code.let decl (Code.coal I D k)).updateCont! k', s₁) := by
    rw [Code.coal, Code.exch]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure]
    rw [hexch]
    dsimp only
    cases coalesceArrayExchange? decl k' <;> rfl
  rw [hgo_unfold, hexch_unfold]
  cases hex : coalesceArrayExchange? decl k' with
  | none =>
    exact ⟨.let decl k', st₁, s₁, by simp [Ref.Code.updateCont], by simp [Ref.Code.updateCont], hst₁⟩
  | some action =>
    obtain ⟨out, s₂, hact, -, -, -⟩ :=
      CompilerM.run_of_triple (coalesceArrayExchange?_spec hex s₁ s₁.ngen) (ctx := ctx)
        ⟨StoreEq.refl s₁, rfl⟩
    dsimp only
    rw [hact]
    exact ⟨out, st₁, s₂, rfl, rfl, hst₁⟩

theorem go_jp_eq {decl : FunDecl .impure} {k : Code .impure}
    (ihb : CoalCodeEq decl.value) (ihk : CoalGoEq k) : CoalGoEq (.jp decl k) := by
  cases decl with | mk fvarId binderName params type val =>
  intro I D st hst ctx s
  obtain ⟨b', s₁, hcb, heb⟩ := ihb ctx s
  let decl' : FunDecl .impure := ⟨fvarId, binderName, params, type, b'⟩
  let s₁' : CompilerM.State := { s₁ with lctx := s₁.lctx.addFunDecl decl' }
  obtain ⟨k', st₂, s₂, hgk, hek, hst₂⟩ := ihk I D st hst ctx s₁'
  have hupd1 : (FunDecl.mk fvarId binderName params type val).updateValue b' ctx s₁ =
      .ok (decl', s₁') := rfl
  have hupd2 : (FunDecl.mk fvarId binderName params type
      (Code.coal (fun _ => 0) (fun _ => 0) val)).updateValue b' ctx s₁ =
      .ok (decl', s₁') := rfl
  refine ⟨.jp decl' k', st₂, s₂, ?_, ?_, hst₂⟩
  · unfold Code.coalesceRC.go
    simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure, ReaderT.pure,
      Except.pure, liftM, monadLift, MonadLift.monadLift, StateT.lift]
    rw [hcb]
    dsimp only
    rw [hupd1]
    dsimp only
    rw [hgk]
    simp [Ref.Code.updateFun]
  · rw [Code.coal, Code.exch]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure]
    simp only [FunDecl.value, FunDecl.fvarId, FunDecl.binderName, FunDecl.params, FunDecl.type] at heb ⊢
    rw [heb]
    dsimp only
    rw [hupd2]
    dsimp only
    rw [hek]
    simp [Ref.Code.updateFun]

private theorem coalAlts_list (alts : List (Alt .impure)) :
    (alts.toArray.attach.map fun ⟨alt, _⟩ =>
      alt.updateCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode)).toList =
    alts.map fun alt => alt.updateCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode) := by
  simp

private theorem list_mapM_cases_eq (alts : List (Alt .impure))
    (ih : ∀ alt ∈ alts, CoalCodeEq alt.getCode) (st : CoalesceRC.State)
    (ctx : CompilerM.Context) (s : CompilerM.State) :
    ∃ alts' s',
      alts.mapM (fun alt => alt.mapCodeM (fun c => (Code.coalesceRC c : M (Code .impure)))) st ctx s =
        .ok ((alts', st), s') ∧
      (alts.map fun alt => alt.updateCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode)).mapM
        (·.mapCodeM Code.exch) ctx s = .ok (alts', s') := by
  induction alts generalizing s with
  | nil => exact ⟨[], s, rfl, rfl⟩
  | cons a as iha =>
    obtain ⟨k', s₁, hck, hek⟩ := ih a List.mem_cons_self ctx s
    obtain ⟨as', s₂, hcas, heas⟩ := iha (fun alt ha => ih alt (List.mem_cons_of_mem _ ha)) s₁
    have hm1 : a.mapCodeM (fun c => (Code.coalesceRC c : M (Code .impure))) st ctx s =
        .ok ((a.updateCode k', st), s₁) := by
      rw [Alt.mapCodeM_eq]
      simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure, ReaderT.pure,
        Except.pure, liftM, monadLift, MonadLift.monadLift, StateT.lift]
      rw [hck]
    have hm2 : (a.updateCode (Code.coal (fun _ => 0) (fun _ => 0) a.getCode)).mapCodeM Code.exch ctx s =
        .ok (a.updateCode k', s₁) := by
      rw [Alt.mapCodeM_eq]
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure]
      have hgc : (a.updateCode (Code.coal (fun _ => 0) (fun _ => 0) a.getCode)).getCode =
          Code.coal (fun _ => 0) (fun _ => 0) a.getCode := by
        cases a with
        | ctorAlt | default => simp [Ref.Alt.updateCode, Alt.getCode]
        | alt _ _ _ hh => nomatch hh
      have huc : (a.updateCode (Code.coal (fun _ => 0) (fun _ => 0) a.getCode)).updateCode k' =
          a.updateCode k' := by
        cases a with
        | ctorAlt | default => simp [Ref.Alt.updateCode]
        | alt _ _ _ hh => nomatch hh
      rw [hgc, hek]; exact congrArg (fun x => Except.ok (x, s₁)) huc
    refine ⟨a.updateCode k' :: as', s₂, ?_, ?_⟩
    · rw [List.mapM_cons]
      simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure, ReaderT.pure,
        Except.pure]
      rw [hm1]; dsimp only; rw [hcas]
    · rw [List.map_cons, List.mapM_cons]
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure]
      rw [hm2]; dsimp only; rw [heas]

theorem go_cases_eq {c : Cases .impure} (ih : ∀ alt ∈ c.alts, CoalCodeEq alt.getCode) :
    CoalGoEq (.cases c) := by
  intro I D st hst ctx s
  rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
  obtain ⟨alts', s', h1, h2⟩ :=
    list_mapM_cases_eq alts (fun alt ha => ih alt (Array.mem_def.2 ha)) st ctx s
  refine ⟨.cases ⟨tn, rt, d, alts'.toArray⟩, st, s', ?_, ?_, ?_⟩
  · unfold Code.coalesceRC.go
    rw [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList]
    simp only [Cases.alts, bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure,
      ReaderT.pure, Except.pure]
    have hmap : (List.toArray <$> alts.mapM (m := M)
        (fun (alt : Alt .impure) => alt.mapCodeM (fun c => (Code.coalesceRC c : M (Code .impure))))) st ctx s =
        Except.ok ((alts'.toArray, st), s') := by
      show (alts.mapM (m := M) (fun (alt : Alt .impure) => alt.mapCodeM (fun c => (Code.coalesceRC c : M (Code .impure)))) st ctx s).map
        (fun p => ((p.1.1.toArray, p.1.2), p.2)) = _
      rw [h1]; rfl
    rw [hmap]
    simp [Ref.Code.updateAlts, Cases.updateAlts]
  · rw [Code.coal, Code.exch]
    rw [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList]
    simp only [Cases.updateAlts, Cases.alts, coalAlts_list]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure]
    have hmap : (List.toArray <$>
        (alts.map fun (alt : Alt .impure) => alt.updateCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode)).mapM (m := CompilerM)
          (·.mapCodeM Code.exch)) ctx s = Except.ok (alts'.toArray, s') := by
      show ((alts.map fun (alt : Alt .impure) => alt.updateCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode)).mapM (m := CompilerM)
        (·.mapCodeM Code.exch) ctx s).map (fun p => (p.1.toArray, p.2)) = _
      rw [h2]; rfl
    rw [hmap]
    simp [Ref.Code.updateAlts, Cases.updateAlts]
  · simpa [Code.incsB, Code.decsB, Code.hasDecB] using hst

theorem coal_eq_all : ∀ c : Code .impure, CoalCodeEq c := by
  apply Code.coalesceRC.induct (motive1 := CoalGoEq) (motive2 := CoalCodeEq)
  case case1 => exact fun _ _ _ _ _ _ ih => go_inc_eq ih
  case case2 => exact fun _ _ _ _ _ _ _ ih => go_dec_eq ih
  case case3 => exact fun _ _ ih => go_let_eq ih
  case case4 => exact fun _ _ ihb ihk => go_jp_eq ihb ihk
  case case5 => exact fun _ ih => go_cases_eq ih
  case case14 =>
    intro code ih ctx s
    obtain ⟨r, st', s', hgo, hexch, -⟩ := ih (fun _ => 0) (fun _ => 0) {} stRel_empty ctx s
    refine ⟨r, s', ?_, hexch⟩
    unfold Code.coalesceRC
    show (Code.coalesceRC.go code {} ctx s).map (fun p => (p.1.1, p.2)) = _
    rw [hgo]; rfl
  case case11 =>
    intro x I D st hst ctx s
    exact ⟨.return x, st, s, by rw [Code.coalesceRC.go]; rfl, by rw [Code.coal, Code.exch]; rfl,
      by simpa [Code.incsB, Code.decsB, Code.hasDecB] using hst⟩
  case case12 =>
    intro x args I D st hst ctx s
    exact ⟨.jmp x args, st, s, by rw [Code.coalesceRC.go]; rfl, by rw [Code.coal, Code.exch]; rfl,
      by simpa [Code.incsB, Code.decsB, Code.hasDecB] using hst⟩
  case case13 =>
    intro ty I D st hst ctx s
    exact ⟨.unreach ty, st, s, by rw [Code.coalesceRC.go]; rfl, by rw [Code.coal, Code.exch]; rfl,
      by simpa [Code.incsB, Code.decsB, Code.hasDecB] using hst⟩
  all_goals
    intros
    rename_i ih
    intro I D st hst ctx s
    obtain ⟨r, st', s', hgo, hexch, hst'⟩ := ih I D st hst ctx s
    apply Exists.intro
    refine ⟨st', s', ?_, ?_, hst'⟩
    · unfold Code.coalesceRC.go
      simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure, ReaderT.pure,
        Except.pure]
      rw [hgo]
    · rw [Code.coal, Code.exch]
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure]
      rw [hexch]; simp [Ref.Code.updateCont]

theorem Code.coalesceRC_eq_exch (c : Code .impure) (ctx : CompilerM.Context) (s : CompilerM.State) :
    Code.coalesceRC c ctx s =
      CoalSpec.Code.exch (CoalSpec.Code.coal (fun _ => 0) (fun _ => 0) c) ctx s := by
  obtain ⟨r, s', h1, h2⟩ := coal_eq_all c ctx s
  rw [h1, h2]

theorem Decl.coalesceRC_eq_exch (decl : Decl .impure) (ctx : CompilerM.Context) (s : CompilerM.State) :
    decl.coalesceRC ctx s = CoalSpec.Decl.exch (CoalSpec.Decl.coal decl) ctx s := by
  unfold Decl.coalesceRC CoalSpec.Decl.exch CoalSpec.Decl.coal
  cases hv : decl.value with
  | code c =>
    rw [DeclValue.mapCodeM_code, DeclValue.mapCode, DeclValue.mapCodeM_code]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure]
    rw [Code.coalesceRC_eq_exch]
  | extern e =>
    rw [DeclValue.mapCodeM_extern, DeclValue.mapCode, DeclValue.mapCodeM_extern]

private theorem list_mapM_coalesceRC_eq_exch (ds : List (Decl .impure))
    (ctx : CompilerM.Context) (s : CompilerM.State) :
    ds.mapM (m := CompilerM) (fun decl => do checkSystem "LCNF compiler"; decl.coalesceRC) ctx s =
      (ds.map CoalSpec.Decl.coal).mapM (m := CompilerM) CoalSpec.Decl.exch ctx s := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, List.mapM_cons, List.mapM_cons]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure]
    have hchk : checkSystem "LCNF compiler" ctx s = .ok ((), s) := by
      obtain ⟨_, _, h, hpost⟩ :=
        CompilerM.run_of_triple
          (checkSystem_spec "LCNF compiler" (post := fun r _ s' => r = () ∧ s' = s))
          (ctx := ctx) (s := s) ⟨rfl, rfl⟩
      rcases hpost with ⟨rfl, rfl⟩
      exact h
    rw [hchk]
    dsimp only
    rw [Decl.coalesceRC_eq_exch]
    cases CoalSpec.Decl.exch (CoalSpec.Decl.coal d) ctx s with
    | error e => rfl
    | ok v =>
      dsimp only
      have hih := ih v.2
      simp only [bind] at hih
      rw [hih]

/--
Running `coalesceRC` is identical to running `CoalSpec.Decl.coal` followed by `CoalSpec.exchDecls`.
-/
theorem coalesceRC_run_eq_exch
    (decls : Array (Decl .impure)) (ctx : CompilerM.Context) (s : CompilerM.State) :
    coalesceRC.run decls ctx s = CoalSpec.exchDecls (decls.map CoalSpec.Decl.coal) ctx s := by
  change decls.mapM (m := CompilerM)
      (fun decl => do checkSystem "LCNF compiler"; decl.coalesceRC) ctx s =
    CoalSpec.exchDecls (decls.map CoalSpec.Decl.coal) ctx s
  rw [CoalSpec.exchDecls, Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, Array.toList_map]
  show (decls.toList.mapM (m := CompilerM)
      (fun decl => do checkSystem "LCNF compiler"; decl.coalesceRC) ctx s).map
      (fun p => (p.1.toArray, p.2)) =
    ((decls.toList.map CoalSpec.Decl.coal).mapM (m := CompilerM) CoalSpec.Decl.exch ctx s).map
      (fun p => (p.1.toArray, p.2))
  rw [list_mapM_coalesceRC_eq_exch]

end Lean.Compiler.LCNF
