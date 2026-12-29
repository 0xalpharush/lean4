module

public import Verif.VerifiedLcnfImpure.Passes.CoalesceRC
public import Verif.VerifiedLcnfImpure.Semantics.Builtins
public import Verif.VerifiedLcnfImpure.Semantics.Generic.Builtins
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Heap.Lemmas
import all Verif.VerifiedLcnfImpure.Semantics.Heap.Wp
import all Verif.VerifiedLcnfImpure.Semantics.Builtins
import all Verif.VerifiedLcnfImpure.Semantics.Generic.All
import all Verif.VerifiedLcnfImpure.Semantics.Generic.Builtins
import all Verif.VerifiedLcnfImpure.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
The array-exchange stage (`Code.exch`, `Decl.exch`, `exchDecls`) factored out of `coalesceRC`:
bottom-up application of `coalesceArrayExchange?` on coalesced code.

We characterize its behavior via `ExchRel`, prove it preserves `Decls.WF`, `Decl.ImpureTypesKnown`,
`StoreEq`, `NGenFresh`, and declaration signatures, and prove Heap-level refinement under
`Heap.Env.withBuiltins Δ₀` given `BuiltinSigsAgree`.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.CoalSpec

open Sem ImpureType

/-! ## The factored array-exchange pass -/

/-- Bottom-up application of `coalesceArrayExchange?` on impure code. -/
def Code.exch (code : Code .impure) : CompilerM (Code .impure) := do
  match code with
  | .let decl k =>
    let k ← Code.exch k
    if let some exchange := coalesceArrayExchange? decl k then
      return ← exchange
    return code.updateCont! k
  | .jp decl k =>
    let value ← Code.exch decl.value
    let decl ← decl.updateValue value
    let k ← Code.exch k
    return code.updateFun! decl k
  | .cases c =>
    let alts ← c.alts.mapMonoM (·.mapCodeM Code.exch)
    return code.updateAlts! alts
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. =>
    let k ← Code.exch k
    return code.updateCont! k
  | .return .. | .jmp .. | .unreach .. | .fun .. => return code
termination_by sizeOf code

def Decl.exch (decl : Decl .impure) : CompilerM (Decl .impure) := do
  let value ← decl.value.mapCodeM Code.exch
  return { decl with value }

def exchDecls (decls : Array (Decl .impure)) : CompilerM (Array (Decl .impure)) :=
  decls.mapM Decl.exch

/-! ## Relational specification -/

/-- Helper for the borrowed get name in an array exchange. -/
def exchGetB (natIndex : Bool) : Name :=
  if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed

/-- Helper for the exclusive no-dec set name in an array exchange. -/
def exchPutNoDec (natIndex : Bool) : Name :=
  if natIndex then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec

/-- A single array-exchange rewrite introducing the fresh binder `arr`. -/
inductive ExchStep (arr : FVarId) : Code .impure → Code .impure → Prop
  | plain {read write : LetDecl .impure} {rest : Code .impure}
      {natIndex : Bool} {xs i v : FVarId} {bn : Name}
      (hget : read.value = .fap (if natIndex then ``Array.getInternal else ``Array.uget)
        #[.erased, .fvar xs, .fvar i, .erased])
      (hput : write.value = .fap (if natIndex then ``Array.set else ``Array.uset)
        #[.erased, .fvar xs, .fvar i, .fvar v, .erased])
      (hv : v ≠ read.fvarId) :
      ExchStep arr
        (.let read (.let write rest))
        (.let ⟨arr, bn, write.type, .fap ``Array.ensureExclusive #[.erased, .fvar xs]⟩
          (.let { read with value := (.fap (exchGetB natIndex) #[.erased, .fvar arr, .fvar i, .erased]) }
            (.let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) }
              rest)))
  | placeholder {read d write : LetDecl .impure} {rest : Code .impure}
      {info : CtorInfo} {natIndex : Bool} {xs i v : FVarId} {bn : Name}
      (hget : read.value = .fap (if natIndex then ``Array.getInternal else ``Array.uget)
        #[.erased, .fvar xs, .fvar i, .erased])
      (hd : d.value = .ctor info #[])
      (hscalar : info.isScalar = true)
      (hput : write.value = .fap (if natIndex then ``Array.set else ``Array.uset)
        #[.erased, .fvar xs, .fvar i, .fvar v, .erased])
      (hv : v ≠ read.fvarId) :
      ExchStep arr
        (.let read (.let d (.let write rest)))
        (.let ⟨arr, bn, write.type, .fap ``Array.ensureExclusive #[.erased, .fvar xs]⟩
          (.let { read with value := (.fap (exchGetB natIndex) #[.erased, .fvar arr, .fvar i, .erased]) }
            (.let d
              (.let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) }
                rest))))

mutual

/-- Relational specification of `Code.exch` tracking name-generator evolution `g ↦ g'`. -/
inductive ExchRel : NameGenerator → NameGenerator → Code .impure → Code .impure → Prop
  | refl {g c} : ExchRel g g c c
  | let_ {g g' decl k k'} : ExchRel g g' k k' → ExchRel g g' (.let decl k) (.let decl k')
  | letExch {g g₁ decl k k' out} :
      ExchRel g g₁ k k' →
      ExchStep ⟨g₁.curr⟩ (.let decl k') out →
      ExchRel g g₁.next (.let decl k) out
  | jp {g g₁ g₂ decl b' k k'} :
      ExchRel g g₁ decl.value b' →
      ExchRel g₁ g₂ k k' →
      ExchRel g g₂ (.jp decl k) (.jp ⟨decl.fvarId, decl.binderName, decl.params, decl.type, b'⟩ k')
  | cases {g g' c alts'} :
      AltsExchRel g g' c.alts.toList alts'.toList →
      ExchRel g g' (.cases c) (.cases (c.updateAlts alts'))
  | inc {g g' x n chk p k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.inc x n chk p k h) (.inc x n chk p k' h)
  | dec {g g' x n chk p o k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.dec x n chk p o k h) (.dec x n chk p o k' h)
  | del {g g' x k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.del x k h) (.del x k' h)
  | oset {g g' x i y k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.oset x i y k h) (.oset x i y k' h)
  | uset {g g' x i y k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.uset x i y k h) (.uset x i y k' h)
  | sset {g g' x i o y ty k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.sset x i o y ty k h) (.sset x i o y ty k' h)
  | setTag {g g' x i k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.setTag x i k h) (.setTag x i k' h)

inductive AltsExchRel : NameGenerator → NameGenerator → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {g} : AltsExchRel g g [] []
  | ctor {g g₁ g₂ info k k' h as as'} :
      ExchRel g g₁ k k' →
      AltsExchRel g₁ g₂ as as' →
      AltsExchRel g g₂ (.ctorAlt info k h :: as) (.ctorAlt info k' h :: as')
  | default {g g₁ g₂ k k' as as'} :
      ExchRel g g₁ k k' →
      AltsExchRel g₁ g₂ as as' →
      AltsExchRel g g₂ (.default k :: as) (.default k' :: as')

end

/-! ## Monadic soundness of `Code.exch` -/

theorem coalesceArrayExchange?_spec
    {read : LetDecl .impure} {k : Code .impure} {action : CompilerM (Code .impure)}
    (h : coalesceArrayExchange? read k = some action) (σ : CompilerM.State) (g : NameGenerator) :
    ⦃fun _ s => StoreEq σ s ∧ s.ngen = g⦄
    action
    ⦃fun r _ s' => ExchStep ⟨g.curr⟩ (.let read k) r ∧ s'.ngen = g.next ∧ StoreEq σ s'⦄ := by
  rcases read with ⟨rfv, rbn, rty, rval⟩
  cases rval <;> try (cases h)
  rename_i get as hrp
  rcases as with ⟨_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩⟩ <;> try (cases h)
  cases a0 <;> try (cases h)
  cases a1 <;> try (cases h)
  cases a2 <;> try (cases h)
  cases a3 <;> try (cases h)
  rename_i xs i
  let read : LetDecl .impure := ⟨rfv, rbn, rty, .fap get #[.erased, .fvar xs, .fvar i, .erased]⟩
  change
    ((if (get == ``Array.getInternal || get == ``Array.uget) = true then some () else none).bind
      fun _ =>
        let (placeholder?, k') := match k with
          | .let d rest =>
            match d.value with
            | .ctor info #[] => if info.isScalar then (some d, rest) else (none, k)
            | _ => (none, k)
          | _ => (none, k)
        match k' with
        | .let write rest =>
          match write.value with
          | .fap put #[.erased, .fvar ys, .fvar j, .fvar v, .erased] =>
            let natIndex := get == ``Array.getInternal
            (if (xs == ys && i == j && v != rfv) = true then some () else none).bind fun _ =>
            (if (put == (if natIndex then ``Array.set else ``Array.uset)) = true then some () else none).bind fun _ =>
            some do
              let arr ← mkLetDecl (← mkFreshBinderName `xs) write.type
                (.fap ``Array.ensureExclusive #[.erased, .fvar xs])
              let getB := if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
              let putND := if natIndex then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
              let read' ← read.updateValue (.fap getB #[.erased, .fvar arr.fvarId, .fvar i, .erased])
              let write' ← write.updateValue (.fap putND #[.erased, .fvar arr.fvarId, .fvar i, .fvar v, .erased])
              let k := Code.let write' rest
              let k := if let some d := placeholder? then .let d k else k
              return .let arr (.let read' k)
          | _ => none
        | _ => none) = some action at h
  cases hget : (get == ``Array.getInternal || get == ``Array.uget)
  · rw [hget] at h; cases h
  rw [hget] at h
  rw [ite_eq_left rfl] at h
  dsimp only [Option.bind_some] at h
  have hget_eq : get = (if (get == ``Array.getInternal) then ``Array.getInternal else ``Array.uget) := by
    by_cases hg1 : get == ``Array.getInternal
    · simp [beq_iff_eq.1 hg1]
    · simp only [hg1, Bool.false_or, beq_iff_eq] at hget
      simp [hget]
  cases k <;> try (cases h)
  rename_i d rest
  rcases d with ⟨dfv, dbn, dty, dval⟩
  cases dval <;> try (cases h)
  · -- placeholder: `d.value = .ctor info cs`
    rename_i info cs hdp
    rcases cs with ⟨_ | _⟩ <;> try (cases h)
    let d : LetDecl .impure := ⟨dfv, dbn, dty, .ctor info #[]⟩
    change
      (match (if info.isScalar = true then (some d, rest) else (none, .let d rest)) with
       | (placeholder?, k') =>
         match k' with
         | .let write rest =>
           match write.value with
           | .fap put #[.erased, .fvar ys, .fvar j, .fvar v, .erased] =>
             let natIndex := get == ``Array.getInternal
             (if (xs == ys && i == j && v != rfv) = true then some () else none).bind fun _ =>
             (if (put == (if natIndex then ``Array.set else ``Array.uset)) = true then some () else none).bind fun _ =>
             some do
               let arr ← mkLetDecl (← mkFreshBinderName `xs) write.type
                 (.fap ``Array.ensureExclusive #[.erased, .fvar xs])
               let getB := if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
               let putND := if natIndex then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
               let read' ← read.updateValue (.fap getB #[.erased, .fvar arr.fvarId, .fvar i, .erased])
               let write' ← write.updateValue (.fap putND #[.erased, .fvar arr.fvarId, .fvar i, .fvar v, .erased])
               let k := Code.let write' rest
               let k := if let some d := placeholder? then .let d k else k
               return .let arr (.let read' k)
           | _ => none
         | _ => none) = some action at h
    cases hsc : info.isScalar
    · rw [hsc] at h; cases h
    rw [hsc] at h
    cases rest <;> try (cases h)
    rename_i write rest'
    rcases write with ⟨wfv, wbn, wty, wval⟩
    cases wval <;> try (cases h)
    rename_i put bs hwp
    rcases bs with ⟨_ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩⟩ <;> try (cases h)
    cases b0 <;> try (cases h)
    cases b1 <;> try (cases h)
    cases b2 <;> try (cases h)
    cases b3 <;> try (cases h)
    cases b4 <;> try (cases h)
    rename_i ys j v
    let write : LetDecl .impure := ⟨wfv, wbn, wty, .fap put #[.erased, .fvar ys, .fvar j, .fvar v, .erased]⟩
    change
      ((if (xs == ys && i == j && v != rfv) = true then some () else none).bind fun _ =>
       (if (put == (if get == ``Array.getInternal then ``Array.set else ``Array.uset)) = true then some () else none).bind fun _ =>
       some do
         let arr ← mkLetDecl (← mkFreshBinderName `xs) wty
           (.fap ``Array.ensureExclusive #[.erased, .fvar xs])
         let getB := if get == ``Array.getInternal then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
         let putND := if get == ``Array.getInternal then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
         let read' ← read.updateValue (.fap getB #[.erased, .fvar arr.fvarId, .fvar i, .erased])
         let write' ← write.updateValue (.fap putND #[.erased, .fvar arr.fvarId, .fvar i, .fvar v, .erased])
         return .let arr (.let read' (.let d (.let write' rest')))) = some action at h
    cases hg2 : (xs == ys && i == j && v != rfv)
    · rw [hg2] at h; cases h
    rw [hg2] at h; rw [ite_eq_left rfl] at h; dsimp only [Option.bind_some] at h
    cases hg3 : (put == (if get == ``Array.getInternal then ``Array.set else ``Array.uset))
    · rw [hg3] at h; cases h
    rw [hg3] at h; rw [ite_eq_left rfl] at h; dsimp only [Option.bind_some] at h
    cases h
    have hxs : ys = xs := (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hg2).1).1).symm
    have hi : j = i := (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hg2).1).2).symm
    have hv : v ≠ rfv := by simpa [bne_iff_ne] using (Bool.and_eq_true_iff.1 hg2).2
    have hput : put = (if get == ``Array.getInternal then ``Array.set else ``Array.uset) := beq_iff_eq.1 hg3
    subst hxs; subst hi
    vcgen
    · rename_i hstore hngen
      subst hngen
      exact ExchStep.placeholder (natIndex := get == ``Array.getInternal)
        (by rw [← hget_eq]) rfl hsc (by rw [← hput]) hv
    · rename_i hngen; rw [hngen]
    · rename_i hstore _; exact hstore
  · -- plain: `d.value = .fap put bs`
    rename_i put bs hdp
    rcases bs with ⟨_ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩⟩ <;> try (cases h)
    cases b0 <;> try (cases h)
    cases b1 <;> try (cases h)
    cases b2 <;> try (cases h)
    cases b3 <;> try (cases h)
    cases b4 <;> try (cases h)
    rename_i ys j v
    let write : LetDecl .impure := ⟨dfv, dbn, dty, .fap put #[.erased, .fvar ys, .fvar j, .fvar v, .erased]⟩
    change
      ((if (xs == ys && i == j && v != rfv) = true then some () else none).bind fun _ =>
       (if (put == (if get == ``Array.getInternal then ``Array.set else ``Array.uset)) = true then some () else none).bind fun _ =>
       some do
         let arr ← mkLetDecl (← mkFreshBinderName `xs) dty
           (.fap ``Array.ensureExclusive #[.erased, .fvar xs])
         let getB := if get == ``Array.getInternal then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
         let putND := if get == ``Array.getInternal then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
         let read' ← read.updateValue (.fap getB #[.erased, .fvar arr.fvarId, .fvar i, .erased])
         let write' ← write.updateValue (.fap putND #[.erased, .fvar arr.fvarId, .fvar i, .fvar v, .erased])
         return .let arr (.let read' (.let write' rest))) = some action at h
    cases hg2 : (xs == ys && i == j && v != rfv)
    · rw [hg2] at h; cases h
    rw [hg2] at h; rw [ite_eq_left rfl] at h; dsimp only [Option.bind_some] at h
    cases hg3 : (put == (if get == ``Array.getInternal then ``Array.set else ``Array.uset))
    · rw [hg3] at h; cases h
    rw [hg3] at h; rw [ite_eq_left rfl] at h; dsimp only [Option.bind_some] at h
    cases h
    have hxs : ys = xs := (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hg2).1).1).symm
    have hi : j = i := (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hg2).1).2).symm
    have hv : v ≠ rfv := by simpa [bne_iff_ne] using (Bool.and_eq_true_iff.1 hg2).2
    have hput : put = (if get == ``Array.getInternal then ``Array.set else ``Array.uset) := beq_iff_eq.1 hg3
    subst hxs; subst hi
    vcgen
    · rename_i hstore hngen
      subst hngen
      exact ExchStep.plain (natIndex := get == ``Array.getInternal)
        (by rw [← hget_eq]) (by rw [← hput]) hv
    · rename_i hngen; rw [hngen]
    · rename_i hstore _; exact hstore

theorem list_mapM_exch_spec
    {alts : List (Alt .impure)} {σ : CompilerM.State}
    (ih : ∀ alt ∈ alts, ∀ (g : NameGenerator),
      ⦃fun _ s => StoreEq σ s ∧ s.ngen = g⦄
      Code.exch alt.getCode
      ⦃fun r _ s' => ExchRel g s'.ngen alt.getCode r ∧ StoreEq σ s'⦄)
    (g : NameGenerator) :
    ⦃fun _ s => StoreEq σ s ∧ s.ngen = g⦄
    alts.mapM (·.mapCodeM Code.exch)
    ⦃fun r _ s' => AltsExchRel g s'.ngen alts r ∧ StoreEq σ s'⦄ := by
  induction alts generalizing g with
  | nil =>
    rw [List.mapM_nil, CompilerM.triple_iff]
    intro ctx s ⟨hst, hng⟩
    exact ⟨hng ▸ .nil, hst⟩
  | cons a as iha =>
    have h1 := ih a (by simp) g
    have h2 : ∀ g₁,
        ⦃fun _ s => StoreEq σ s ∧ s.ngen = g₁⦄
        as.mapM (·.mapCodeM Code.exch)
        ⦃fun r _ s' => AltsExchRel g₁ s'.ngen as r ∧ StoreEq σ s'⦄ :=
      fun g₁ => iha (fun alt ha => ih alt (by simp [ha])) g₁
    rw [List.mapM_cons, CompilerM.triple_iff]
    intro ctx s ⟨hst, hng⟩
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure]
    have hm1 : a.mapCodeM Code.exch ctx s =
        match Code.exch a.getCode ctx s with
        | .ok (k', s₁) => .ok (a.updateCode k', s₁)
        | .error e => .error e := by
      rw [Alt.mapCodeM_eq]
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure]
      cases Code.exch a.getCode ctx s <;> rfl
    rw [hm1]
    obtain ⟨k', s₁, hk₁, hr₁, hst₁⟩ := CompilerM.run_of_triple h1 (ctx := ctx) ⟨hst, hng⟩
    rw [hk₁]
    dsimp only
    obtain ⟨as', s₂, has₂, hr₂, hst₂⟩ := CompilerM.run_of_triple (h2 s₁.ngen) (ctx := ctx) ⟨hst₁, rfl⟩
    rw [has₂]
    refine ⟨?_, hst₂⟩
    cases a with
    | ctorAlt info k hh =>
      simpa [Ref.Alt.updateCode, Alt.getCode] using AltsExchRel.ctor hr₁ hr₂
    | default k =>
      simpa [Ref.Alt.updateCode, Alt.getCode] using AltsExchRel.default hr₁ hr₂
    | alt _ _ _ hh => nomatch hh

theorem Code.exch_spec (c : Code .impure) (σ : CompilerM.State) (g : NameGenerator) :
    ⦃fun _ s => StoreEq σ s ∧ s.ngen = g⦄
    Code.exch c
    ⦃fun r _ s' => ExchRel g s'.ngen c r ∧ StoreEq σ s'⦄ := by
  induction c using Code.exch.induct generalizing g with
  | case1 decl k ih =>
    rw [CompilerM.triple_iff]
    intro ctx s ⟨hst, hng⟩
    unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨k', s₁, hk₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (ih g) (ctx := ctx) ⟨hst, hng⟩
    rw [hk₁]
    dsimp only
    cases hex : coalesceArrayExchange? decl k' with
    | none =>
      exact ⟨by simpa [Ref.Code.updateCont] using ExchRel.let_ hr₁, hst₁⟩
    | some action =>
      obtain ⟨out, s₂, ha₂, hstep, hng₂, hst₂⟩ :=
        CompilerM.run_of_triple (coalesceArrayExchange?_spec hex σ s₁.ngen) (ctx := ctx) ⟨hst₁, rfl⟩
      dsimp only
      rw [ha₂]
      exact ⟨hng₂ ▸ ExchRel.letExch hr₁ hstep, hst₂⟩
  | case2 decl k ihb ihk =>
    rw [CompilerM.triple_iff]
    intro ctx s ⟨hst, hng⟩
    unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨b', s₁, hb₁, hrb₁, hst₁⟩ := CompilerM.run_of_triple (ihb g) (ctx := ctx) ⟨hst, hng⟩
    rw [hb₁]
    dsimp only
    have hupd : decl.updateValue b' ctx s₁ =
        .ok (⟨decl.fvarId, decl.binderName, decl.params, decl.type, b'⟩,
          { s₁ with lctx := s₁.lctx.addFunDecl ⟨decl.fvarId, decl.binderName, decl.params, decl.type, b'⟩ }) := by
      cases decl; rfl
    rw [hupd]
    dsimp only
    have hst₁' : StoreEq σ { s₁ with lctx := s₁.lctx.addFunDecl ⟨decl.fvarId, decl.binderName, decl.params, decl.type, b'⟩ } := hst₁
    obtain ⟨k', s₂, hk₂, hrk₂, hst₂⟩ := CompilerM.run_of_triple (ihk s₁.ngen) (ctx := ctx) ⟨hst₁', rfl⟩
    rw [hk₂]
    exact ⟨by simpa [Ref.Code.updateFun] using ExchRel.jp hrb₁ hrk₂, hst₂⟩
  | case3 c ih =>
    rw [CompilerM.triple_iff]
    intro ctx s ⟨hst, hng⟩
    unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList]
    have hm := list_mapM_exch_spec (fun alt ha g' => ih alt (Array.mem_def.2 ha) g') g
    obtain ⟨alts', s₁, hm₁, hralts, hst₁⟩ := CompilerM.run_of_triple hm (ctx := ctx) ⟨hst, hng⟩
    have hmap : (List.toArray <$> List.mapM (fun x : Alt .impure => x.mapCodeM Code.exch) c.alts.toList) ctx s =
        Except.ok (alts'.toArray, s₁) := by
      show (List.mapM (fun x : Alt .impure => x.mapCodeM Code.exch) c.alts.toList ctx s).map (fun p => (p.1.toArray, p.2)) = _
      rw [hm₁]; rfl
    rw [hmap]
    exact ⟨by simpa [Ref.Code.updateAlts] using ExchRel.cases (alts' := alts'.toArray) (by simpa using hralts), hst₁⟩
  | case4 x n chk p k h ih =>
    rw [CompilerM.triple_iff]; intro ctx s ⟨hst, hng⟩; unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨k', s₁, hk₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (ih g) (ctx := ctx) ⟨hst, hng⟩
    rw [hk₁]; exact ⟨by simpa [Ref.Code.updateCont] using ExchRel.inc hr₁, hst₁⟩
  | case5 x n chk p o k h ih =>
    rw [CompilerM.triple_iff]; intro ctx s ⟨hst, hng⟩; unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨k', s₁, hk₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (ih g) (ctx := ctx) ⟨hst, hng⟩
    rw [hk₁]; exact ⟨by simpa [Ref.Code.updateCont] using ExchRel.dec hr₁, hst₁⟩
  | case6 x k h ih =>
    rw [CompilerM.triple_iff]; intro ctx s ⟨hst, hng⟩; unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨k', s₁, hk₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (ih g) (ctx := ctx) ⟨hst, hng⟩
    rw [hk₁]; exact ⟨by simpa [Ref.Code.updateCont] using ExchRel.del hr₁, hst₁⟩
  | case7 x i y k h ih =>
    rw [CompilerM.triple_iff]; intro ctx s ⟨hst, hng⟩; unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨k', s₁, hk₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (ih g) (ctx := ctx) ⟨hst, hng⟩
    rw [hk₁]; exact ⟨by simpa [Ref.Code.updateCont] using ExchRel.oset hr₁, hst₁⟩
  | case8 x i y k h ih =>
    rw [CompilerM.triple_iff]; intro ctx s ⟨hst, hng⟩; unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨k', s₁, hk₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (ih g) (ctx := ctx) ⟨hst, hng⟩
    rw [hk₁]; exact ⟨by simpa [Ref.Code.updateCont] using ExchRel.uset hr₁, hst₁⟩
  | case9 x i o y ty k h ih =>
    rw [CompilerM.triple_iff]; intro ctx s ⟨hst, hng⟩; unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨k', s₁, hk₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (ih g) (ctx := ctx) ⟨hst, hng⟩
    rw [hk₁]; exact ⟨by simpa [Ref.Code.updateCont] using ExchRel.sset hr₁, hst₁⟩
  | case10 x i k h ih =>
    rw [CompilerM.triple_iff]; intro ctx s ⟨hst, hng⟩; unfold Code.exch
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨k', s₁, hk₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (ih g) (ctx := ctx) ⟨hst, hng⟩
    rw [hk₁]; exact ⟨by simpa [Ref.Code.updateCont] using ExchRel.setTag hr₁, hst₁⟩
  | case11 | case12 | case13 | case14 =>
    rw [CompilerM.triple_iff]; intro ctx s ⟨hst, hng⟩; unfold Code.exch
    exact ⟨hng ▸ .refl, hst⟩

/-- Relational specification of `Decl.exch`. -/
structure DeclExchRel (g g' : NameGenerator) (d d' : Decl .impure) : Prop where
  name : d'.name = d.name
  params : d'.params = d.params
  type : d'.type = d.type
  value : match d.value, d'.value with
    | .code c, .code c' => ExchRel g g' c c'
    | .extern e, .extern e' => e' = e ∧ g' = g
    | _, _ => False

theorem Decl.exch_spec (decl : Decl .impure) (σ : CompilerM.State) (g : NameGenerator) :
    ⦃fun _ s => StoreEq σ s ∧ s.ngen = g⦄
    Decl.exch decl
    ⦃fun r _ s' => DeclExchRel g s'.ngen decl r ∧ StoreEq σ s'⦄ := by
  rw [CompilerM.triple_iff]
  intro ctx s ⟨hst, hng⟩
  unfold Decl.exch
  cases hv : decl.value with
  | code c =>
    rw [DeclValue.mapCodeM_code]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨c', s₁, hc₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (Code.exch_spec c σ g) (ctx := ctx) ⟨hst, hng⟩
    rw [hc₁]
    exact ⟨⟨rfl, rfl, rfl, by simpa [hv] using hr₁⟩, hst₁⟩
  | extern e =>
    rw [DeclValue.mapCodeM_extern]
    exact ⟨⟨rfl, rfl, rfl, by simp [hv, hng]⟩, hst⟩

inductive DeclsExchRel : NameGenerator → NameGenerator → List (Decl .impure) → List (Decl .impure) → Prop
  | nil {g} : DeclsExchRel g g [] []
  | cons {g g₁ g₂ d d' ds ds'} :
      DeclExchRel g g₁ d d' → DeclsExchRel g₁ g₂ ds ds' →
      DeclsExchRel g g₂ (d :: ds) (d' :: ds')

theorem exchDecls_list_spec (ds : List (Decl .impure)) (σ : CompilerM.State) (g : NameGenerator) :
    ⦃fun _ s => StoreEq σ s ∧ s.ngen = g⦄
    ds.mapM Decl.exch
    ⦃fun r _ s' => DeclsExchRel g s'.ngen ds r ∧ StoreEq σ s'⦄ := by
  induction ds generalizing g with
  | nil =>
    rw [List.mapM_nil, CompilerM.triple_iff]
    intro ctx s ⟨hst, hng⟩
    exact ⟨hng ▸ .nil, hst⟩
  | cons d ds ih =>
    rw [List.mapM_cons, CompilerM.triple_iff]
    intro ctx s ⟨hst, hng⟩
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    obtain ⟨d', s₁, hd₁, hr₁, hst₁⟩ := CompilerM.run_of_triple (Decl.exch_spec d σ g) (ctx := ctx) ⟨hst, hng⟩
    rw [hd₁]
    dsimp only
    obtain ⟨ds', s₂, hds₂, hr₂, hst₂⟩ := CompilerM.run_of_triple (ih s₁.ngen) (ctx := ctx) ⟨hst₁, rfl⟩
    rw [hds₂]
    exact ⟨.cons hr₁ hr₂, hst₂⟩

theorem exchDecls_spec (ds : Array (Decl .impure)) (σ : CompilerM.State) (g : NameGenerator) :
    ⦃fun _ s => StoreEq σ s ∧ s.ngen = g⦄
    exchDecls ds
    ⦃fun r _ s' => DeclsExchRel g s'.ngen ds.toList r.toList ∧ StoreEq σ s'⦄ := by
  rw [exchDecls, Array.mapM_eq_mapM_toList, CompilerM.triple_iff]
  intro ctx s ⟨hst, hng⟩
  obtain ⟨r, s', hr, hrel, hst'⟩ :=
    CompilerM.run_of_triple (exchDecls_list_spec ds.toList σ g) (ctx := ctx) ⟨hst, hng⟩
  have hmap : (List.toArray <$> List.mapM Decl.exch ds.toList) ctx s = .ok (r.toArray, s') := by
    show (List.mapM Decl.exch ds.toList ctx s).map (fun p => (p.1.toArray, p.2)) = _
    rw [hr]; rfl
  rw [hmap]
  simpa using ⟨hrel, hst'⟩

/-! ## Syntactic invariants of `ExchStep` and `ExchRel` -/

mutual

theorem ExchRel.ngle : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' → NGLe g g'
  | _, _, _, _, .refl => NGLe.refl _
  | _, _, _, _, .letExch h _ => (ExchRel.ngle h).trans (NGLe.next _)
  | _, _, _, _, .jp h1 h2 => (ExchRel.ngle h1).trans (ExchRel.ngle h2)
  | _, _, _, _, .cases h => AltsExchRel.ngle h
  | _, _, _, _, .let_ h | _, _, _, _, .inc h | _, _, _, _, .dec h | _, _, _, _, .del h
  | _, _, _, _, .oset h | _, _, _, _, .uset h | _, _, _, _, .sset h | _, _, _, _, .setTag h =>
    ExchRel.ngle h

theorem AltsExchRel.ngle : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → NGLe g g'
  | _, _, _, _, .nil => NGLe.refl _
  | _, _, _, _, .ctor h1 h2 | _, _, _, _, .default h1 h2 => (ExchRel.ngle h1).trans (AltsExchRel.ngle h2)

end

theorem DeclExchRel.ngle {g g' : NameGenerator} {d d' : Decl .impure} (h : DeclExchRel g g' d d') :
    NGLe g g' := by
  have hv := h.value
  cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv
  case code.code => exact hv.ngle
  case extern.extern => exact hv.2 ▸ NGLe.refl _

theorem DeclsExchRel.ngle {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') : NGLe g g' := by
  induction h with
  | nil => exact NGLe.refl _
  | cons h1 _ ih => exact h1.ngle.trans ih

theorem ExchStep.binders {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    Code.binders rhs = arr :: Code.binders lhs := by
  cases h <;> rfl

theorem ExchStep.fv {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    ∀ x, Code.fv rhs x → Code.fv lhs x := by
  cases h with
  | plain hget hput hv =>
    intro x hx
    simp only [Code.fv, LetValue.fv, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, Arg.fvar.injEq, false_or, hget, hput] at hx ⊢
    rcases hx with rfl | ⟨hne_arr, h2⟩
    · exact .inl (.inl rfl)
    · rcases h2 with (rfl | rfl) | ⟨hne_read, h3⟩
      · exact absurd rfl hne_arr
      · exact .inl (.inr rfl)
      · rcases h3 with (rfl | rfl | rfl) | ⟨hne_write, hrest⟩
        · exact absurd rfl hne_arr
        · exact .inl (.inr rfl)
        · exact .inr ⟨hne_read, .inl (.inr (.inr rfl))⟩
        · exact .inr ⟨hne_read, .inr ⟨hne_write, hrest⟩⟩
  | placeholder hget hd _ hput hv =>
    intro x hx
    simp only [Code.fv, LetValue.fv, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, Arg.fvar.injEq, false_or, hget, hd, hput] at hx ⊢
    rcases hx with rfl | ⟨hne_arr, h2⟩
    · exact .inl (.inl rfl)
    · rcases h2 with (rfl | rfl) | ⟨hne_read, h3⟩
      · exact absurd rfl hne_arr
      · exact .inl (.inr rfl)
      · rcases h3 with ⟨hne_d, h4⟩
        rcases h4 with (rfl | rfl | rfl) | ⟨hne_write, hrest⟩
        · exact absurd rfl hne_arr
        · exact .inl (.inr rfl)
        · exact .inr ⟨hne_read, ⟨hne_d, .inl (.inr (.inr rfl))⟩⟩
        · exact .inr ⟨hne_read, ⟨hne_d, .inr ⟨hne_write, hrest⟩⟩⟩

theorem ExchStep.jfv {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    ∀ x, Code.jfv rhs x → Code.jfv lhs x := by
  cases h <;> intro x hx <;> simpa [Code.jfv] using hx

theorem ExchStep.casesWF {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    Code.CasesWF lhs → Code.CasesWF rhs := by
  cases h <;> intro hwf <;> simpa [Code.CasesWF, Code.AllH, Head.CasesWF] using hwf

theorem ExchStep.impureTypesKnown {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    Code.ImpureTypesKnown lhs → Code.ImpureTypesKnown rhs := by
  cases h with
  | plain _ _ _ =>
    intro htk
    simp only [Code.ImpureTypesKnown, Code.AllH, Code.all_let, Head.lift_let,
      Head.ImpureTypesKnown, LetValue.ImpureTypesKnown] at htk ⊢
    exact ⟨⟨htk.2.1.1, trivial⟩, ⟨htk.1.1, trivial⟩, ⟨htk.2.1.1, trivial⟩, htk.2.2⟩
  | placeholder _ _ _ _ _ =>
    intro htk
    simp only [Code.ImpureTypesKnown, Code.AllH, Code.all_let, Head.lift_let,
      Head.ImpureTypesKnown, LetValue.ImpureTypesKnown] at htk ⊢
    exact ⟨⟨htk.2.2.1.1, trivial⟩, ⟨htk.1.1, trivial⟩, htk.2.1, ⟨htk.2.2.1.1, trivial⟩, htk.2.2.2⟩

mutual

theorem ExchRel.fv : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    ∀ x, Code.fv c' x → Code.fv c x
  | _, _, _, _, .refl, _, hx => hx
  | _, _, _, _, .let_ h, x, hx =>
    hx.imp id fun ⟨hne, hk⟩ => ⟨hne, ExchRel.fv h x hk⟩
  | _, _, _, _, .letExch h hstep, x, hx =>
    (hstep.fv x hx).imp id fun ⟨hne, hk⟩ => ⟨hne, ExchRel.fv h x hk⟩
  | _, _, _, _, .jp h1 h2, x, hx => by
    rw [Code.fv_jp] at hx ⊢
    exact hx.imp (fun ⟨hp, hb⟩ => ⟨hp, ExchRel.fv h1 x hb⟩) (ExchRel.fv h2 x)
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, x, hx => by
    simp only [Cases.updateAlts, Code.fv] at hx ⊢
    exact hx.imp id (AltsExchRel.fv h x)
  | _, _, _, _, .inc h, x, hx | _, _, _, _, .dec h, x, hx
  | _, _, _, _, .del h, x, hx | _, _, _, _, .setTag h, x, hx =>
    hx.imp id (ExchRel.fv h x)
  | _, _, _, _, .oset h, x, hx | _, _, _, _, .uset h, x, hx | _, _, _, _, .sset h, x, hx =>
    hx.imp id fun h2 => h2.imp id (ExchRel.fv h x)

theorem AltsExchRel.fv : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → ∀ x, Alts.fv as' x → Alts.fv as x
  | _, _, _, _, .nil, _, hx => hx
  | _, _, _, _, .ctor h1 h2, x, hx | _, _, _, _, .default h1 h2, x, hx =>
    hx.imp (ExchRel.fv h1 x) (AltsExchRel.fv h2 x)

end

mutual

theorem ExchRel.jfv : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    ∀ x, Code.jfv c' x → Code.jfv c x
  | _, _, _, _, .refl, _, hx => hx
  | _, _, _, _, .letExch h hstep, x, hx => ExchRel.jfv h x (hstep.jfv x hx)
  | _, _, _, _, .jp h1 h2, x, hx => by
    rw [Code.jfv_jp] at hx ⊢
    exact hx.imp (ExchRel.jfv h1 x) (fun ⟨hne, hk⟩ => ⟨hne, ExchRel.jfv h2 x hk⟩)
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, x, hx => by
    simp only [Cases.updateAlts, Code.jfv] at hx ⊢
    exact AltsExchRel.jfv h x hx
  | _, _, _, _, .let_ h, x, hx | _, _, _, _, .inc h, x, hx | _, _, _, _, .dec h, x, hx
  | _, _, _, _, .del h, x, hx | _, _, _, _, .oset h, x, hx | _, _, _, _, .uset h, x, hx
  | _, _, _, _, .sset h, x, hx | _, _, _, _, .setTag h, x, hx =>
    ExchRel.jfv h x hx

theorem AltsExchRel.jfv : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → ∀ x, Alts.jfv as' x → Alts.jfv as x
  | _, _, _, _, .nil, _, hx => hx
  | _, _, _, _, .ctor h1 h2, x, hx | _, _, _, _, .default h1 h2, x, hx =>
    hx.imp (ExchRel.jfv h1 x) (AltsExchRel.jfv h2 x)

end

mutual

theorem ExchRel.binders_mem : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    ∀ x ∈ Code.binders c', x ∈ Code.binders c ∨ GenRange g g' x
  | _, _, _, _, .refl, _, hx => .inl hx
  | _, _, _, _, .let_ h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl List.mem_cons_self
    · exact (ExchRel.binders_mem h x hx).imp (List.mem_cons_of_mem _) id
  | _, _, _, _, .letExch h hstep, x, hx => by
    rw [hstep.binders] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ((GenRange.curr _).of_le h.ngle (Nat.le_refl _))
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl List.mem_cons_self
      · exact (ExchRel.binders_mem h x hx).imp (List.mem_cons_of_mem _)
          fun hr => hr.le (NGLe.next _).2
  | _, _, _, _, .jp h1 h2, x, hx => by
    rw [Code.binders_jp] at hx ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl List.mem_cons_self
    · rcases List.mem_append.1 hx with hleft | hk
      · rcases List.mem_append.1 hleft with hp | hb
        · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp)))
        · exact (ExchRel.binders_mem h1 x hb).imp
            (fun hb' => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hb')))
            (fun hr => hr.le h2.ngle.2)
      · exact (ExchRel.binders_mem h2 x hk).imp
          (fun hk' => List.mem_cons_of_mem _ (List.mem_append_right _ hk'))
          (fun hr => hr.of_le h1.ngle (Nat.le_refl _))
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, x, hx => by
    simp only [Cases.updateAlts, Code.binders] at hx ⊢
    exact AltsExchRel.binders_mem h x hx
  | _, _, _, _, .inc h, x, hx | _, _, _, _, .dec h, x, hx | _, _, _, _, .del h, x, hx
  | _, _, _, _, .oset h, x, hx | _, _, _, _, .uset h, x, hx | _, _, _, _, .sset h, x, hx
  | _, _, _, _, .setTag h, x, hx =>
    ExchRel.binders_mem h x hx

theorem AltsExchRel.binders_mem : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → ∀ x ∈ Alts.binders as', x ∈ Alts.binders as ∨ GenRange g g' x
  | _, _, _, _, .nil, _, hx => .inl hx
  | _, _, _, _, .ctor h1 h2, x, hx | _, _, _, _, .default h1 h2, x, hx => by
    rcases List.mem_append.1 hx with h1x | h2x
    · exact (ExchRel.binders_mem h1 x h1x).imp
        (List.mem_append_left _) (fun hr => hr.le h2.ngle.2)
    · exact (AltsExchRel.binders_mem h2 x h2x).imp
        (List.mem_append_right _) (fun hr => hr.of_le h1.ngle (Nat.le_refl _))

end

mutual

theorem ExchRel.binders_nodup : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    (Code.binders c).Nodup → NGFresh g (Code.binders c) → (Code.binders c').Nodup
  | _, _, _, _, .refl, hnd, _ => hnd
  | _, _, _, _, .let_ h, hnd, hng => by
    simp only [Code.binders, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => ?_, ExchRel.binders_nodup h hnd.2 (hng.sub fun _ => List.mem_cons_of_mem _)⟩
    rcases ExchRel.binders_mem h _ hm with hk | hr
    · exact hnd.1 hk
    · exact hng.not_gen List.mem_cons_self hr
  | _, _, _, _, .letExch h hstep, hnd, hng => by
    rw [hstep.binders]
    simp only [Code.binders, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => ?_, fun hm => ?_,
      ExchRel.binders_nodup h hnd.2 (hng.sub fun _ => List.mem_cons_of_mem _)⟩
    · rcases List.mem_cons.1 hm with he | hk'
      · exact hng.not_genRange h.ngle List.mem_cons_self (he ▸ GenRange.curr _)
      · rcases ExchRel.binders_mem h _ hk' with hk | hr
        · exact hng.not_genRange h.ngle (List.mem_cons_of_mem _ hk) (GenRange.curr _)
        · exact hr.disj (Nat.le_refl _) (GenRange.curr _)
    · rcases ExchRel.binders_mem h _ hm with hk | hr
      · exact hnd.1 hk
      · exact hng.not_gen List.mem_cons_self hr
  | _, _, _, _, .jp h1 h2, hnd, hng => by
    rw [Code.binders_jp] at hnd hng ⊢
    rw [List.nodup_cons, List.nodup_append, List.nodup_append] at hnd ⊢
    have hng_b : NGFresh _ (Code.binders _) :=
      hng.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hx))
    have hng_k : NGFresh _ (Code.binders _) :=
      (hng.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)).mono h1.ngle
    refine ⟨fun hm => ?_, ⟨hnd.2.1.1, ExchRel.binders_nodup h1 hnd.2.1.2.1 hng_b, fun x hx y hy he => ?_⟩,
      ExchRel.binders_nodup h2 hnd.2.2.1 hng_k, fun x hx y hy he => ?_⟩
    · rcases List.mem_append.1 hm with hleft | hk'
      · rcases List.mem_append.1 hleft with hp | hb'
        · exact hnd.1 (List.mem_append_left _ (List.mem_append_left _ hp))
        · rcases ExchRel.binders_mem h1 _ hb' with hb | hr1
          · exact hnd.1 (List.mem_append_left _ (List.mem_append_right _ hb))
          · exact hng.not_gen List.mem_cons_self hr1
      · rcases ExchRel.binders_mem h2 _ hk' with hk | hr2
        · exact hnd.1 (List.mem_append_right _ hk)
        · exact hng.not_genRange h1.ngle List.mem_cons_self hr2
    · subst he
      rcases ExchRel.binders_mem h1 x hy with hb | hr
      · exact hnd.2.1.2.2 x hx x hb rfl
      · exact hng.not_gen (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) hr
    · subst he
      rcases ExchRel.binders_mem h2 x hy with hk | hr2
      · rcases List.mem_append.1 hx with hp | hb'
        · exact hnd.2.2.2 x (List.mem_append_left _ hp) x hk rfl
        · rcases ExchRel.binders_mem h1 x hb' with hb | hr1
          · exact hnd.2.2.2 x (List.mem_append_right _ hb) x hk rfl
          · exact hng.not_gen (List.mem_cons_of_mem _ (List.mem_append_right _ hk)) hr1
      · rcases List.mem_append.1 hx with hp | hb'
        · exact hng.not_genRange h1.ngle (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp))) hr2
        · rcases ExchRel.binders_mem h1 x hb' with hb | hr1
          · exact hng.not_genRange h1.ngle (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hb))) hr2
          · exact hr1.disj (Nat.le_refl _) hr2
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, hnd, hng => by
    simp only [Cases.updateAlts, Code.binders] at hnd hng ⊢
    exact AltsExchRel.binders_nodup h hnd hng
  | _, _, _, _, .inc h, hnd, hng | _, _, _, _, .dec h, hnd, hng | _, _, _, _, .del h, hnd, hng
  | _, _, _, _, .oset h, hnd, hng | _, _, _, _, .uset h, hnd, hng | _, _, _, _, .sset h, hnd, hng
  | _, _, _, _, .setTag h, hnd, hng => by
    simpa [Code.binders] using ExchRel.binders_nodup h hnd hng

theorem AltsExchRel.binders_nodup : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → (Alts.binders as).Nodup → NGFresh g (Alts.binders as) →
    (Alts.binders as').Nodup
  | _, _, _, _, .nil, hnd, _ => hnd
  | _, _, _, _, .ctor h1 h2, hnd, hng | _, _, _, _, .default h1 h2, hnd, hng => by
    simp only [Alts.binders, List.nodup_append] at hnd ⊢
    have hng1 : NGFresh _ (Code.binders _) := hng.sub fun _ => List.mem_append_left _
    have hng2 : NGFresh _ (Alts.binders _) := (hng.sub fun _ => List.mem_append_right _).mono h1.ngle
    refine ⟨ExchRel.binders_nodup h1 hnd.1 hng1, AltsExchRel.binders_nodup h2 hnd.2.1 hng2,
      fun x hx y hy he => ?_⟩
    subst he
    rcases ExchRel.binders_mem h1 x hx with hk | hr1
    · rcases AltsExchRel.binders_mem h2 x hy with has | hr2
      · exact hnd.2.2 x hk x has rfl
      · exact hng.not_genRange h1.ngle (List.mem_append_left _ hk) hr2
    · rcases AltsExchRel.binders_mem h2 x hy with has | hr2
      · exact hng.not_gen (List.mem_append_right _ has) hr1
      · exact hr1.disj (Nat.le_refl _) hr2

end

theorem AltsExchRel.map_info : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → as'.map Alt.info? = as.map Alt.info?
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .ctor _ h2 => by simp [Alt.info?, AltsExchRel.map_info h2]
  | _, _, _, _, .default _ h2 => by simp [Alt.info?, AltsExchRel.map_info h2]

mutual

theorem ExchRel.casesWF : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    Code.CasesWF c → Code.CasesWF c'
  | _, _, _, _, .refl, hwf => hwf
  | _, _, _, _, .letExch h hstep, hwf => hstep.casesWF ⟨trivial, ExchRel.casesWF h hwf.2⟩
  | _, _, _, _, .jp h1 h2, hwf =>
    have hwf := (Code.all_jp _ _).1 hwf
    (Code.all_jp _ _).2 ⟨hwf.1, ExchRel.casesWF h1 hwf.2.1, ExchRel.casesWF h2 hwf.2.2⟩
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, hwf => by
    simp only [Code.CasesWF, Code.AllH, Code.all_cases_mk, Head.lift_cases, Head.CasesWF,
      Cases.updateAlts] at hwf ⊢
    exact ⟨by simpa [AltsExchRel.map_info h, Cases.alts] using hwf.1, AltsExchRel.casesWF h hwf.2⟩
  | _, _, _, _, .let_ h, hwf | _, _, _, _, .inc h, hwf | _, _, _, _, .dec h, hwf
  | _, _, _, _, .del h, hwf | _, _, _, _, .oset h, hwf | _, _, _, _, .uset h, hwf
  | _, _, _, _, .sset h, hwf | _, _, _, _, .setTag h, hwf =>
    ⟨hwf.1, ExchRel.casesWF h hwf.2⟩

theorem AltsExchRel.casesWF : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → Alts.CasesWF as → Alts.CasesWF as'
  | _, _, _, _, .nil, hwf => hwf
  | _, _, _, _, .ctor h1 h2, hwf | _, _, _, _, .default h1 h2, hwf =>
    ⟨ExchRel.casesWF h1 hwf.1, AltsExchRel.casesWF h2 hwf.2⟩

end

mutual

theorem ExchRel.impureTypesKnown : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    Code.ImpureTypesKnown c → Code.ImpureTypesKnown c'
  | _, _, _, _, .refl, htk => htk
  | _, _, _, _, .letExch h hstep, htk => hstep.impureTypesKnown ⟨htk.1, ExchRel.impureTypesKnown h htk.2⟩
  | _, _, _, _, .jp h1 h2, htk =>
    have htk := (Code.all_jp _ _).1 htk
    (Code.all_jp _ _).2 ⟨htk.1, ExchRel.impureTypesKnown h1 htk.2.1, ExchRel.impureTypesKnown h2 htk.2.2⟩
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, htk => by
    dsimp [Code.ImpureTypesKnown, Code.AllH, Code.All, Head.lift, Head.ImpureTypesKnown,
      Cases.updateAlts] at htk ⊢
    exact ⟨htk.1, AltsExchRel.impureTypesKnown h htk.2⟩
  | _, _, _, _, .let_ h, htk | _, _, _, _, .inc h, htk | _, _, _, _, .dec h, htk
  | _, _, _, _, .del h, htk | _, _, _, _, .oset h, htk | _, _, _, _, .uset h, htk
  | _, _, _, _, .sset h, htk | _, _, _, _, .setTag h, htk =>
    ⟨htk.1, ExchRel.impureTypesKnown h htk.2⟩

theorem AltsExchRel.impureTypesKnown : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → Alts.ImpureTypesKnown as → Alts.ImpureTypesKnown as'
  | _, _, _, _, .nil, htk => htk
  | _, _, _, _, .ctor h1 h2, htk | _, _, _, _, .default h1 h2, htk =>
    ⟨ExchRel.impureTypesKnown h1 htk.1, AltsExchRel.impureTypesKnown h2 htk.2⟩

end

/-! ## `NGFreshAll` and hygiene propagation -/

/-- `g` does not generate any bound or free (value or join-point) variable of `c`. -/
def Code.NGFreshAll (g : NameGenerator) (c : Code .impure) : Prop :=
  NGFresh g (Code.binders c) ∧ ∀ x, Code.fv c x ∨ Code.jfv c x → ¬ GenFrom g x

theorem Code.NGFreshAll.mono {g g' : NameGenerator} {c : Code .impure}
    (h : Code.NGFreshAll g c) (hle : NGLe g g') : Code.NGFreshAll g' c :=
  ⟨h.1.mono hle, fun x hx hg => h.2 x hx (hg.mono hle)⟩

theorem Code.NGFreshAll.of_decl {g : NameGenerator} {d : Decl .impure} {c : Code .impure}
    (hwf : Decl.WF d) (hng : NGenFresh g d) (hv : d.value = .code c) :
    Code.NGFreshAll g c := by
  have hcl := hwf.closed
  simp only [Decl.Closed, hv] at hcl
  refine ⟨NGFresh.sub hng fun x hx => ?_, fun x hx ⟨i, hi, he⟩ => ?_⟩
  · simp [Decl.vars, hv, hx]
  · rcases hx with hfv | hjfv
    · exact hng x (by simp [Decl.vars, hv, hcl.1 x hfv]) i hi he
    · exact hcl.2 x hjfv

theorem Code.NGFreshAll.let_cont {g : NameGenerator} {decl : LetDecl .impure} {k : Code .impure}
    (h : Code.NGFreshAll g (.let decl k)) : Code.NGFreshAll g k := by
  refine ⟨h.1.sub fun _ => List.mem_cons_of_mem _, fun x hx => ?_⟩
  by_cases he : x = decl.fvarId
  · subst he; exact h.1.not_genFrom List.mem_cons_self
  · rcases hx with hfv | hjfv
    · exact h.2 x (.inl (.inr ⟨he, hfv⟩))
    · exact h.2 x (.inr hjfv)

theorem Code.NGFreshAll.jp_value {g : NameGenerator} {decl : FunDecl .impure} {k : Code .impure}
    (h : Code.NGFreshAll g (.jp decl k)) : Code.NGFreshAll g decl.value := by
  have h1 := h.1
  rw [Code.binders_jp] at h1
  refine ⟨h1.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hx)),
    fun x hx => ?_⟩
  by_cases hp : x ∈ decl.params.toList.map (·.fvarId)
  · exact h1.not_genFrom (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp)))
  · rcases hx with hfv | hjfv
    · exact h.2 x (.inl ((Code.fv_jp _ _ _).2 (.inl ⟨hp, hfv⟩)))
    · exact h.2 x (.inr ((Code.jfv_jp _ _ _).2 (.inl hjfv)))

theorem Code.NGFreshAll.jp_cont {g : NameGenerator} {decl : FunDecl .impure} {k : Code .impure}
    (h : Code.NGFreshAll g (.jp decl k)) : Code.NGFreshAll g k := by
  have h1 := h.1
  rw [Code.binders_jp] at h1
  refine ⟨h1.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx), fun x hx => ?_⟩
  by_cases he : x = decl.fvarId
  · subst he; exact h1.not_genFrom List.mem_cons_self
  · rcases hx with hfv | hjfv
    · exact h.2 x (.inl ((Code.fv_jp _ _ _).2 (.inr hfv)))
    · exact h.2 x (.inr ((Code.jfv_jp _ _ _).2 (.inr ⟨he, hjfv⟩)))

theorem Code.NGFreshAll.alt {g : NameGenerator} {cs : Cases .impure} {a : Alt .impure}
    (h : Code.NGFreshAll g (.cases cs)) (ha : a ∈ cs.alts) : Code.NGFreshAll g a.getCode :=
  ⟨h.1.sub fun _ hx => (Code.binders_sublist_of_mem ha).subset hx, fun x hx =>
    h.2 x (hx.imp (fun hfv => (Code.fv_cases _ _).2 (.inr ⟨a, ha, hfv⟩))
                  (fun hjfv => (Code.jfv_cases _ _).2 ⟨a, ha, hjfv⟩))⟩

theorem Code.NGFreshAll.cont {g : NameGenerator} {c k : Code .impure}
    (h : Code.NGFreshAll g c) (hb : Code.binders k = Code.binders c)
    (hfv : ∀ x, Code.fv k x → Code.fv c x) (hjfv : ∀ x, Code.jfv k x → Code.jfv c x) :
    Code.NGFreshAll g k :=
  ⟨hb ▸ h.1, fun x hx => h.2 x (hx.imp (hfv x) (hjfv x))⟩

theorem ExchRel.hygienic {g g' : NameGenerator} {c c' : Code .impure}
    (h : ExchRel g g' c c') (hhyg : Code.Hygienic c) (hng : Code.NGFreshAll g c) :
    Code.Hygienic c' := by
  refine ⟨h.binders_nodup hhyg.1 hng.1, fun x hx hm => ?_⟩
  have hxc : Code.fv c x ∨ Code.jfv c x := hx.imp (h.fv x) (h.jfv x)
  rcases h.binders_mem x hm with hb | hr
  · exact hhyg.2 x hxc hb
  · exact hng.2 x hxc hr.genFrom

/-! ## Declaration-level syntactic invariants -/

theorem DeclExchRel.wf {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (hwf : Decl.WF d) (hng : NGenFresh g d) : Decl.WF d' := by
  have hu := hwf.uniqueBinders
  have hcl := hwf.closed
  have hcw := hwf.casesWF
  have hv := hr.value
  cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv
  case code.code c c' =>
    have hng_b : NGFresh g (Code.binders c) := NGFresh.sub hng fun _ hx => by simp [Decl.vars, h1, hx]
    have hng_p : NGFresh g (Decl.paramIds d) := NGFresh.sub hng fun _ hx => by simp [Decl.vars, h1, hx]
    simp only [Decl.UniqueBinders, h1, List.nodup_append] at hu
    simp only [Decl.Closed, h1] at hcl
    refine ⟨?_, ?_, ?_⟩
    · simp only [Decl.UniqueBinders, h2, Decl.paramIds, hr.params, List.nodup_append]
      refine ⟨hu.1, hv.binders_nodup hu.2.1 hng_b, fun x hx y hy he => ?_⟩
      subst he
      rcases hv.binders_mem x hy with hb | hrg
      · exact hu.2.2 x hx x hb rfl
      · exact hng_p.not_gen hx hrg
    · simp only [Decl.Closed, h2, Decl.paramIds, hr.params]
      exact ⟨fun x hx => hcl.1 x (hv.fv x hx), fun x hx => hcl.2 x (hv.jfv x hx)⟩
    · simp only [Decl.CasesWF, Decl.AllH, Decl.All, h1, h2] at hcw ⊢
      exact hv.casesWF hcw
  case extern.extern =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [Decl.UniqueBinders, h1, h2, Decl.paramIds, hr.params] using hu
    · simp [Decl.Closed, h2]
    · simp [Decl.CasesWF, Decl.AllH, Decl.All, h2]

theorem DeclExchRel.impureTypesKnown {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (htk : Decl.ImpureTypesKnown d) : Decl.ImpureTypesKnown d' := by
  refine ⟨hr.type ▸ htk.1, hr.params ▸ htk.2.1, ?_⟩
  have hv := hr.value
  have h3 := htk.2.2
  cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv
  case code.code c c' =>
    simp only [Decl.All, h1, h2] at h3 ⊢
    exact hv.impureTypesKnown h3
  case extern.extern => simp [Decl.All, h2]

theorem DeclExchRel.ngenFresh {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (hng : NGenFresh g d) : NGenFresh g' d' := by
  have hv := hr.value
  intro x hx i hi he
  simp only [Decl.vars, Decl.paramIds, hr.params] at hx
  rcases List.mem_append.1 hx with hp | hb
  · exact (NGenFresh.mono hng hr.ngle) x (by simp [Decl.vars, Decl.paramIds, hp]) i hi he
  · cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv hb
    case code.code =>
      rcases hv.binders_mem x hb with hbc | hrg
      · exact (NGenFresh.mono hng hr.ngle) x (by simp [Decl.vars, h1, hbc]) i hi he
      · exact hrg.vfresh i hi he
    case extern.extern => simp at hb

theorem DeclsExchRel.sigs {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') :
    ds'.map (fun x => (x.name, x.params, x.type)) = ds.map (fun x => (x.name, x.params, x.type)) := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.name, hr.params, hr.type, ih]

theorem DeclsExchRel.names {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') :
    ds'.map (·.name) = ds.map (·.name) := by
  have := congrArg (List.map Prod.fst) h.sigs
  simpa [List.map_map, Function.comp_def] using this

theorem DeclsExchRel.mem_right {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') {d' : Decl .impure} (hd' : d' ∈ ds') :
    ∃ g₁ g₂ d, d ∈ ds ∧ NGLe g g₁ ∧ NGLe g₂ g' ∧ DeclExchRel g₁ g₂ d d' := by
  induction h with
  | nil => simp at hd'
  | cons hr hrest ih =>
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact ⟨_, _, _, List.mem_cons_self, NGLe.refl _, hrest.ngle, hr⟩
    · obtain ⟨g₁, g₂, d, hd, hle1, hle2, hrel⟩ := ih hd'
      exact ⟨g₁, g₂, d, List.mem_cons_of_mem _ hd, hr.ngle.trans hle1, hle2, hrel⟩

theorem DeclsExchRel.mem_left {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') {d : Decl .impure} (hd : d ∈ ds) :
    ∃ d' ∈ ds', d'.name = d.name := by
  induction h with
  | nil => simp at hd
  | cons hr _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, List.mem_cons_self, hr.name⟩
    · obtain ⟨d', hd', hn⟩ := ih hd
      exact ⟨d', List.mem_cons_of_mem _ hd', hn⟩

/-! ## Heap algebra for array exchange -/

namespace HeapAlg

open Heap

@[simp]
theorem state_set_same (σ : Heap.State) (a : Addr) (o : Obj) :
    (σ.set a o).heap a = some o := by
  simp [Heap.State.set]

@[simp]
theorem state_set_ne (σ : Heap.State) {a b : Addr} (o : Obj) (h : b ≠ a) :
    (σ.set a o).heap b = σ.heap b := by
  simp [Heap.State.set, h]

theorem state_set_overwrite (σ : Heap.State) (a : Addr) (o₁ o₂ : Obj) :
    (σ.set a o₁).set a o₂ = σ.set a o₂ := by
  cases σ; simp only [Heap.State.set, Heap.State.mk.injEq, and_true]
  funext c; by_cases h : c = a <;> simp [h]

theorem state_set_comm (σ : Heap.State) {a b : Addr} (h : a ≠ b) (o₁ o₂ : Obj) :
    (σ.set a o₁).set b o₂ = (σ.set b o₂).set a o₁ := by
  cases σ; simp only [Heap.State.set, Heap.State.mk.injEq, and_true]
  funext c; by_cases h1 : c = a <;> by_cases h2 : c = b <;> simp_all

theorem state_set_id {σ : Heap.State} {a : Addr} {o : Obj} (h : σ.heap a = some o) :
    σ.set a o = σ := by
  cases σ; simp only [Heap.State.set, Heap.State.mk.injEq, and_true]
  funext c; by_cases hc : c = a <;> simp_all

theorem incAll?_persistent {σ σ' : Heap.State} {a : Addr} {d : ObjData} {vs : List Val}
    (ha : σ.heap a = some ⟨0, d⟩) (h : σ.incAll? vs = some σ') :
    σ'.heap a = some ⟨0, d⟩ := by
  induction vs generalizing σ with
  | nil => simp [State.incAll?] at h; exact h ▸ ha
  | cons v vs ih =>
    cases v with
    | box _ => exact ih ha h
    | scalar _ => simp [State.incAll?] at h
    | ptr b =>
      simp only [State.incAll?] at h
      cases hb : σ.heap b with
      | none => simp [hb] at h
      | some o =>
        rcases o with ⟨rc, db⟩
        cases rc with
        | zero => simp only [hb] at h; exact ih ha h
        | succ r =>
          simp only [hb] at h
          have hne : a ≠ b := by rintro rfl; rw [ha] at hb; cases hb
          exact ih (by simp [hne, ha]) h

theorem incAll?_pos {σ σ' : Heap.State} {a : Addr} {rc : Nat} {d : ObjData} {vs : List Val}
    (ha : σ.heap a = some ⟨rc + 1, d⟩) (h : σ.incAll? vs = some σ') :
    σ'.heap a = some ⟨rc + 1 + vs.countP (·.isPtrTo a), d⟩ := by
  induction vs generalizing σ rc with
  | nil => simp [State.incAll?] at h; exact h ▸ ha
  | cons v vs ih =>
    cases v with
    | box _ =>
      simpa [Val.isPtrTo, List.countP_cons] using ih ha h
    | scalar _ => simp [State.incAll?] at h
    | ptr b =>
      simp only [State.incAll?] at h
      cases hb : σ.heap b with
      | none => simp [hb] at h
      | some o =>
        rcases o with ⟨rcb, db⟩
        cases rcb with
        | zero =>
          simp only [hb] at h
          have hne : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb
          simpa [Val.isPtrTo, List.countP_cons, beq_eq_false_iff_ne.2 hne] using ih ha h
        | succ r =>
          simp only [hb] at h
          by_cases hba : b = a
          · subst hba
            rw [ha] at hb; cases hb
            have hstep := ih (σ := σ.set b ⟨rc + 2, d⟩) (rc := rc + 1) (by simp) h
            have hpt : (Val.ptr b).isPtrTo b = true := by simp [Val.isPtrTo]
            simp only [List.countP_cons, hpt, ↓reduceIte]
            rw [hstep]; congr 2; omega
          · have hstep := ih (σ := σ.set b ⟨r + 2, db⟩) (rc := rc) (by simp [Ne.symm hba, ha]) h
            simpa [Val.isPtrTo, List.countP_cons, beq_eq_false_iff_ne.2 hba] using hstep

theorem incAll?_set_rc {σ σ₂ : Heap.State} {b : Addr} {rcb : Nat} {db : ObjData} {vs : List Val}
    (hb : σ.heap b = some ⟨rcb + 1, db⟩)
    (h : (σ.set b ⟨rcb + 2, db⟩).incAll? vs = some σ₂) :
    ∃ σ₂',
      σ.incAll? vs = some σ₂' ∧
      σ₂'.heap b = some ⟨rcb + 1 + vs.countP (·.isPtrTo b), db⟩ ∧
      σ₂ = σ₂'.set b ⟨rcb + 2 + vs.countP (·.isPtrTo b), db⟩ := by
  induction vs generalizing σ rcb with
  | nil =>
    simp [State.incAll?] at h
    exact ⟨σ, rfl, hb, h.symm⟩
  | cons v vs ih =>
    cases v with
    | box _ =>
      simpa [State.incAll?, Val.isPtrTo, List.countP_cons] using ih hb h
    | scalar _ => simp [State.incAll?] at h
    | ptr c =>
      by_cases hcb : c = b
      · subst hcb
        simp only [State.incAll?, state_set_same, hb] at h ⊢
        rw [state_set_overwrite] at h
        have hstep := ih (σ := σ.set c ⟨rcb + 2, db⟩) (rcb := rcb + 1) (by simp)
          (by simpa [state_set_overwrite] using h)
        obtain ⟨σ₂', h1, h2, h3⟩ := hstep
        have hpt : (Val.ptr c).isPtrTo c = true := by simp [Val.isPtrTo]
        refine ⟨σ₂', h1, ?_, ?_⟩
        · simp only [List.countP_cons, hpt, ↓reduceIte]; rw [h2]; congr 2; omega
        · simp only [List.countP_cons, hpt, ↓reduceIte]; rw [h3]; congr 2; omega
      · simp only [State.incAll?, state_set_ne _ _ hcb] at h ⊢
        cases hc : σ.heap c with
        | none => simp [hc] at h
        | some o =>
          rcases o with ⟨rcc, dc⟩
          cases rcc with
          | zero =>
            simp only [hc] at h ⊢
            simpa [Val.isPtrTo, List.countP_cons, beq_eq_false_iff_ne.2 hcb] using ih hb h
          | succ r =>
            simp only [hc] at h ⊢
            rw [state_set_comm σ (Ne.symm hcb)] at h
            have hstep := ih (σ := σ.set c ⟨r + 2, dc⟩) (rcb := rcb) (by simp [Ne.symm hcb, hb]) h
            simpa [Val.isPtrTo, List.countP_cons, beq_eq_false_iff_ne.2 hcb] using hstep

mutual

theorem decRef_persistent : ∀ {σ σ' : Heap.State} {a b : Addr} {db : ObjData},
    DecRef σ a σ' → σ.heap b = some ⟨0, db⟩ → σ'.heap b = some ⟨0, db⟩
  | _, _, _, _, _, .persistent _, hb => hb
  | _, _, a, b, _, .shared ha, hb => by
    have hne : b ≠ a := by rintro rfl; rw [hb] at ha; cases ha
    simp [hne, hb]
  | _, _, a, b, _, .free ha hall, hb => by
    have hne : b ≠ a := by rintro rfl; rw [hb] at ha; cases ha
    exact decAll_persistent hall (by simp [Heap.State.free, hne, hb])

theorem decAll_persistent : ∀ {σ σ' : Heap.State} {vs : List Val} {b : Addr} {db : ObjData},
    DecAll σ vs σ' → σ.heap b = some ⟨0, db⟩ → σ'.heap b = some ⟨0, db⟩
  | _, _, _, _, _, .nil, hb => hb
  | _, _, _, _, _, .box hall, hb => decAll_persistent hall hb
  | _, _, _, _, _, .ptr href hall, hb => decAll_persistent hall (decRef_persistent href hb)

end

theorem countP_pos_of_getElem? {ys : List Val} {idx : Nat} {b : Addr}
    (h : ys[idx]? = some (.ptr b)) : 0 < ys.countP (·.isPtrTo b) := by
  have hmem : Val.ptr b ∈ ys := List.mem_of_getElem? h
  exact List.countP_pos_iff.2 ⟨.ptr b, hmem, by simp [Val.isPtrTo]⟩

theorem decAll_singleton_box {σ σ' : Heap.State} {n : Nat} (h : DecAll σ [.box n] σ') :
    σ' = σ := by
  cases h with
  | box h => cases h; rfl

theorem decAll_singleton_ptr {σ σ' : Heap.State} {b : Addr} (h : DecAll σ [.ptr b] σ') :
    DecRef σ b σ' := by
  cases h with
  | ptr hr hnil => cases hnil; exact hr

/--
Core heap commutation lemma for `coalesceArrayExchange?`:
`getInternal/uget` (`inc old 1`) followed by `Array.set/uset` (`EnsureExclusive`, overwrite, `DecAll [old]`)
produces the exact same final heap and array pointer as
`EnsureExclusive` followed by `getInternalBorrowed/ugetBorrowed` and `SetExclusiveNoDec`.
-/
theorem arrayExchange_heap_comm
    {σ σ₁ : Heap.State} {a rc idx : Nat} {ys : List Heap.Val} {old v : Heap.Val}
    {K : Addr → Heap.State → Prop}
    (hheap : σ.heap a = some ⟨rc, .arr ys⟩)
    (hnoloop : rc = 1 → Heap.Val.ptr a ∉ ys)
    (hget : ys[idx]? = some old)
    (hold_obj : old.isObj = true)
    (hinc : σ.inc? old 1 true false = some σ₁)
    (hexcl : Heap.EnsureExclusive a σ₁ fun a' ys' σ₂ =>
      ∃ old', ys'[idx]? = some old' ∧
        ∃ σ₄, DecAll (σ₂.set a' ⟨1, .arr (ys'.set idx v)⟩) [old'] σ₄ ∧ K a' σ₄) :
    Heap.EnsureExclusive a σ fun a' _ σ₂ =>
      σ₂.heap a' = some ⟨1, .arr ys⟩ ∧ K a' (σ₂.set a' ⟨1, .arr (ys.set idx v)⟩) := by
  obtain ⟨rc₁, ys₁, hheap₁, hnoloop₁, hall₁, hbody₁⟩ := hexcl
  cases old with
  | scalar _ => simp [Val.isObj] at hold_obj
  | box n =>
    simp only [State.inc?, ↓reduceIte, Option.some.injEq] at hinc
    subst hinc
    rw [hheap] at hheap₁; cases hheap₁
    refine ⟨rc, ys, hheap, hnoloop, hall₁, ?_⟩
    by_cases hrc : rc = 1
    · simp only [hrc, ↓reduceIte] at hbody₁
      simp only [hrc, ↓reduceIte]
      obtain ⟨old', hold', σ₄, hdec, hK⟩ := hbody₁
      rw [hget] at hold'; cases hold'
      obtain rfl := decAll_singleton_box hdec
      exact ⟨hrc ▸ hheap, hK⟩
    · simp only [hrc, ↓reduceIte] at hbody₁
      simp only [hrc, ↓reduceIte]
      obtain ⟨σ₂, σ₃, hincAll, href, hcont⟩ := hbody₁
      refine ⟨σ₂, σ₃, hincAll, href, fun a' ha' => ?_⟩
      obtain ⟨old', hold', σ₄, hdec, hK⟩ := hcont a' ha'
      rw [hget] at hold'; cases hold'
      obtain rfl := decAll_singleton_box hdec
      exact ⟨by simp, hK⟩
  | ptr b =>
    simp only [State.inc?] at hinc
    cases hb : σ.heap b with
    | none => simp [hb] at hinc
    | some ob =>
      rcases ob with ⟨rcb, db⟩
      cases rcb with
      | zero =>
        simp only [hb, Option.some.injEq] at hinc
        subst hinc
        rw [hheap] at hheap₁; cases hheap₁
        refine ⟨rc, ys, hheap, hnoloop, hall₁, ?_⟩
        by_cases hrc : rc = 1
        · simp only [hrc, ↓reduceIte] at hbody₁
          simp only [hrc, ↓reduceIte]
          obtain ⟨old', hold', σ₄, hdec, hK⟩ := hbody₁
          rw [hget] at hold'; cases hold'
          have hba : b ≠ a := by rintro rfl; rw [hheap] at hb; cases hb; omega
          have hdec_ref := decAll_singleton_ptr hdec
          have hpers : DecRef (σ.set a ⟨1, .arr (ys.set idx v)⟩) b (σ.set a ⟨1, .arr (ys.set idx v)⟩) :=
            DecRef.persistent (d := db) (by simp [hba, hb])
          obtain rfl := DecRef.det hdec_ref hpers
          exact ⟨hrc ▸ hheap, hK⟩
        · simp only [hrc, ↓reduceIte] at hbody₁
          simp only [hrc, ↓reduceIte]
          obtain ⟨σ₂, σ₃, hincAll, href, hcont⟩ := hbody₁
          have hb₂ : σ₂.heap b = some ⟨0, db⟩ := incAll?_persistent hb hincAll
          have hb₃ : σ₃.heap b = some ⟨0, db⟩ := decRef_persistent href hb₂
          refine ⟨σ₂, σ₃, hincAll, href, fun a' ha' => ?_⟩
          obtain ⟨old', hold', σ₄, hdec, hK⟩ := hcont a' ha'
          rw [hget] at hold'; cases hold'
          have hba' : b ≠ a' := by rintro rfl; rw [ha'] at hb₃; cases hb₃
          have hdec_ref := decAll_singleton_ptr hdec
          have hpers : DecRef ((σ₃.set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩) b
              ((σ₃.set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩) :=
            DecRef.persistent (d := db) (by simp [hba', hb₃])
          obtain rfl := DecRef.det hdec_ref hpers
          exact ⟨by simp, hK⟩
      | succ r =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hinc
        subst hinc
        by_cases hba : b = a
        · subst hba
          rw [hheap] at hb; cases hb
          have hrc_ne1 : r + 1 ≠ 1 := fun h1 => hnoloop h1 (List.mem_of_getElem? hget)
          have hr_pos : 0 < r := by omega
          have hheap_a₁ : (σ.set b ⟨r + 2, .arr ys⟩).heap b = some ⟨r + 2, .arr ys⟩ := by simp
          rw [hheap_a₁] at hheap₁; cases hheap₁
          have hrc1_ne1 : r + 2 ≠ 1 := by omega
          simp only [hrc1_ne1, ↓reduceIte] at hbody₁
          obtain ⟨σ₂, σ₃, hincAll, href, hcont⟩ := hbody₁
          obtain ⟨σ₂', hincAll', hσ₂'b, hσ₂eq⟩ := incAll?_set_rc hheap hincAll
          let k := ys.countP (·.isPtrTo b)
          have hk_pos : 0 < k := countP_pos_of_getElem? hget
          have href_exp : DecRef σ₂ b (σ₂.set b ⟨r + 1 + k, .arr ys⟩) := by
            have h2 : σ₂.heap b = some ⟨(r + k) + 2, .arr ys⟩ := by
              rw [hσ₂eq, state_set_same]; congr 2; omega
            have := DecRef.shared h2
            simpa [show r + k + 1 = r + 1 + k by omega] using this
          have hσ₃_eq : σ₃ = σ₂' := by
            rw [DecRef.det href href_exp, hσ₂eq, state_set_overwrite, state_set_id hσ₂'b]
          rw [hσ₃_eq] at hcont
          have hσ₂'b' : σ₂'.heap b = some ⟨(r + k - 1) + 2, .arr ys⟩ := by
            rw [hσ₂'b]; congr 2; omega
          have href' : DecRef σ₂' b (σ₂'.set b ⟨r + k, .arr ys⟩) := by
            simpa [show r + k - 1 + 1 = r + k by omega] using DecRef.shared hσ₂'b'
          refine ⟨r + 1, ys, hheap, hnoloop, hall₁, ?_⟩
          simp only [hrc_ne1, ↓reduceIte]
          refine ⟨σ₂', σ₂'.set b ⟨r + k, .arr ys⟩, hincAll', href', fun a' ha' => ?_⟩
          have ha'_ne_b : a' ≠ b := by rintro rfl; simp at ha'
          have ha'_none : σ₂'.heap a' = none := by simpa [ha'_ne_b] using ha'
          obtain ⟨old', hold', σ₄, hdec, hK⟩ := hcont a' ha'_none
          rw [hget] at hold'; cases hold'
          have hdec_ref := decAll_singleton_ptr hdec
          have hset_b : ((σ₂'.set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩).heap b =
              some ⟨(r + k - 1) + 2, .arr ys⟩ := by
            rw [state_set_overwrite, state_set_ne _ _ (Ne.symm ha'_ne_b), hσ₂'b']
          have hdec_exp : DecRef ((σ₂'.set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩) b
              (((σ₂'.set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩).set b ⟨r + k, .arr ys⟩) := by
            simpa [show r + k - 1 + 1 = r + k by omega] using DecRef.shared hset_b
          have hσ₄ : σ₄ = ((σ₂'.set b ⟨r + k, .arr ys⟩).set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩ := by
            rw [DecRef.det hdec_ref hdec_exp, state_set_overwrite, state_set_overwrite,
              state_set_comm σ₂' ha'_ne_b]
          exact ⟨by simp, hσ₄ ▸ hK⟩
        · have hheap_a₁ : (σ.set b ⟨r + 2, db⟩).heap a = some ⟨rc, .arr ys⟩ := by
            rw [state_set_ne _ _ (Ne.symm hba), hheap]
          rw [hheap_a₁] at hheap₁; cases hheap₁
          refine ⟨rc, ys, hheap, hnoloop, hall₁, ?_⟩
          by_cases hrc : rc = 1
          · simp only [hrc, ↓reduceIte] at hbody₁
            simp only [hrc, ↓reduceIte]
            obtain ⟨old', hold', σ₄, hdec, hK⟩ := hbody₁
            rw [hget] at hold'; cases hold'
            have hdec_ref := decAll_singleton_ptr hdec
            have hset_b : ((σ.set b ⟨r + 2, db⟩).set a ⟨1, .arr (ys.set idx v)⟩).heap b =
                some ⟨r + 2, db⟩ := by
              rw [state_set_ne _ _ hba, state_set_same]
            have hdec_exp : DecRef ((σ.set b ⟨r + 2, db⟩).set a ⟨1, .arr (ys.set idx v)⟩) b
                (((σ.set b ⟨r + 2, db⟩).set a ⟨1, .arr (ys.set idx v)⟩).set b ⟨r + 1, db⟩) :=
              DecRef.shared hset_b
            have hσ₄ : σ₄ = σ.set a ⟨1, .arr (ys.set idx v)⟩ := by
              rw [DecRef.det hdec_ref hdec_exp, state_set_comm σ hba, state_set_overwrite,
                state_set_comm σ (Ne.symm hba), state_set_id hb]
            exact ⟨hrc ▸ hheap, hσ₄ ▸ hK⟩
          · simp only [hrc, ↓reduceIte] at hbody₁
            simp only [hrc, ↓reduceIte]
            obtain ⟨σ₂, σ₃, hincAll, href, hcont⟩ := hbody₁
            obtain ⟨σ₂', hincAll', hσ₂'b, hσ₂eq⟩ := incAll?_set_rc hb hincAll
            let k := ys.countP (·.isPtrTo b)
            have hk_pos : 0 < k := countP_pos_of_getElem? hget
            have hdec3 : ∃ σ₃', DecRef σ₂' a σ₃' ∧
                σ₃'.heap b = some ⟨r + 1 + k, db⟩ ∧ σ₃ = σ₃'.set b ⟨r + 2 + k, db⟩ := by
              rcases rc with _ | _ | rc'
              · have ha₂' : σ₂'.heap a = some ⟨0, .arr ys⟩ := incAll?_persistent hheap hincAll'
                have ha₂ : σ₂.heap a = some ⟨0, .arr ys⟩ := by
                  rw [hσ₂eq, state_set_ne _ _ (Ne.symm hba), ha₂']
                obtain rfl := DecRef.det href (DecRef.persistent ha₂)
                exact ⟨σ₂', DecRef.persistent ha₂', hσ₂'b, hσ₂eq⟩
              · exact absurd rfl hrc
              · have ha₂' : σ₂'.heap a = some ⟨(rc' + 1) + 1 + ys.countP (·.isPtrTo a), .arr ys⟩ :=
                  incAll?_pos hheap hincAll'
                let ka := ys.countP (·.isPtrTo a)
                have ha₂'_s : σ₂'.heap a = some ⟨(rc' + ka) + 2, .arr ys⟩ := by
                  rw [ha₂']; congr 2; omega
                have ha₂_s : σ₂.heap a = some ⟨(rc' + ka) + 2, .arr ys⟩ := by
                  rw [hσ₂eq, state_set_ne _ _ (Ne.symm hba), ha₂'_s]
                obtain rfl := DecRef.det href (DecRef.shared ha₂_s)
                refine ⟨σ₂'.set a ⟨rc' + ka + 1, .arr ys⟩, DecRef.shared ha₂'_s, ?_, ?_⟩
                · rw [state_set_ne _ _ hba, hσ₂'b]
                · rw [hσ₂eq, state_set_comm σ₂' hba]
            obtain ⟨σ₃', href', hσ₃'b, hσ₃eq⟩ := hdec3
            refine ⟨σ₂', σ₃', hincAll', href', fun a' ha' => ?_⟩
            have ha'_ne_b : a' ≠ b := by rintro rfl; rw [hσ₃'b] at ha'; cases ha'
            have ha'_none : σ₃.heap a' = none := by rw [hσ₃eq, state_set_ne _ _ ha'_ne_b, ha']
            obtain ⟨old', hold', σ₄, hdec, hK⟩ := hcont a' ha'_none
            rw [hget] at hold'; cases hold'
            have hdec_ref := decAll_singleton_ptr hdec
            have hset_b : ((σ₃.set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩).heap b =
                some ⟨(r + k) + 2, db⟩ := by
              rw [state_set_overwrite, state_set_ne _ _ (Ne.symm ha'_ne_b), hσ₃eq, state_set_same]
              congr 2; omega
            have hdec_exp : DecRef ((σ₃.set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩) b
                (((σ₃.set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩).set b ⟨r + 1 + k, db⟩) := by
              simpa [show r + k + 1 = r + 1 + k by omega] using DecRef.shared hset_b
            have hσ₄ : σ₄ = (σ₃'.set a' ⟨1, .arr ys⟩).set a' ⟨1, .arr (ys.set idx v)⟩ := by
              rw [DecRef.det hdec_ref hdec_exp, state_set_overwrite, state_set_overwrite,
                hσ₃eq, state_set_comm σ₃' (Ne.symm ha'_ne_b), state_set_overwrite,
                state_set_comm σ₃' ha'_ne_b, state_set_id hσ₃'b]
            exact ⟨by simp, hσ₄ ▸ hK⟩

end HeapAlg

/-! ## Builtin contract lookup and ABI helpers -/

namespace BuiltinHelp

open Heap

theorem withBuiltins_getInternal (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.getInternal = arrayGetNatHeap := by
  simp [Heap.Env.withBuiltins, builtinContracts]

theorem withBuiltins_getInternalBorrowed (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.getInternalBorrowed = arrayGetNatBorrowedHeap := by
  simp [Heap.Env.withBuiltins, builtinContracts]

theorem withBuiltins_uget (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.uget = arrayUgetHeap := by
  simp [Heap.Env.withBuiltins, builtinContracts]

theorem withBuiltins_ugetBorrowed (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.ugetBorrowed = arrayUgetBorrowedHeap := by
  simp [Heap.Env.withBuiltins, builtinContracts]

theorem withBuiltins_set (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.set = arraySetNatHeap := by
  simp [Heap.Env.withBuiltins, builtinContracts]

theorem withBuiltins_uset (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.uset = arrayUsetHeap := by
  simp [Heap.Env.withBuiltins, builtinContracts]

theorem withBuiltins_ensureExclusive (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.ensureExclusive = arrayEnsureExclusiveHeap := by
  simp [Heap.Env.withBuiltins, builtinContracts]

theorem withBuiltins_setExclusiveNoDec (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.setExclusiveNoDec = arraySetExclusiveNoDecHeap := by
  simp [Heap.Env.withBuiltins, builtinContracts]

theorem withBuiltins_usetExclusiveNoDec (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.usetExclusiveNoDec = arrayUsetExclusiveNoDecHeap := by
  simp [Heap.Env.withBuiltins, builtinContracts]

theorem hasTys_2 {ps : List (Param .impure)} {b1 b2 : Bool} {t1 t2 : Expr} {v1 v2 : Val}
    (hm : ps.map (fun p => (p.borrow, p.type)) = [(b1, t1), (b2, t2)])
    (h1 : v1.HasTy t1) (h2 : v2.HasTy t2) : Val.HasTys ps [v1, v2] := by
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hm
  exact ⟨hm.1.2 ▸ h1, hm.2.2 ▸ h2, trivial⟩

theorem hasTys_4 {ps : List (Param .impure)} {b1 b2 b3 b4 : Bool} {t1 t2 t3 t4 : Expr}
    {v1 v2 v3 v4 : Val}
    (hm : ps.map (fun p => (p.borrow, p.type)) = [(b1, t1), (b2, t2), (b3, t3), (b4, t4)])
    (h1 : v1.HasTy t1) (h2 : v2.HasTy t2) (h3 : v3.HasTy t3) (h4 : v4.HasTy t4) :
    Val.HasTys ps [v1, v2, v3, v4] := by
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩ <;> simp at hm
  exact ⟨hm.1.2 ▸ h1, hm.2.1.2 ▸ h2, hm.2.2.1.2 ▸ h3, hm.2.2.2.2 ▸ h4, trivial⟩

theorem hasTys_5 {ps : List (Param .impure)} {b1 b2 b3 b4 b5 : Bool} {t1 t2 t3 t4 t5 : Expr}
    {v1 v2 v3 v4 v5 : Val}
    (hm : ps.map (fun p => (p.borrow, p.type)) = [(b1, t1), (b2, t2), (b3, t3), (b4, t4), (b5, t5)])
    (h1 : v1.HasTy t1) (h2 : v2.HasTy t2) (h3 : v3.HasTy t3) (h4 : v4.HasTy t4) (h5 : v5.HasTy t5) :
    Val.HasTys ps [v1, v2, v3, v4, v5] := by
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩ <;> simp at hm
  exact ⟨hm.1.2 ▸ h1, hm.2.1.2 ▸ h2, hm.2.2.1.2 ▸ h3, hm.2.2.2.1.2 ▸ h4, hm.2.2.2.2.2 ▸ h5, trivial⟩

theorem sig_ensureExclusive {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.ensureExclusive]? = some sig ∧
      sig.type = ImpureType.object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.object)] := by
  have hb : { name := ``Array.ensureExclusive,
              params := [(false, ImpureType.erased), (false, ImpureType.object)],
              ret := ImpureType.object } ∈ extraBuiltins := by
    simp [extraBuiltins]
  obtain ⟨sig, hs, ht, hp⟩ := hS.2 _ hb
  exact ⟨sig, hs, ht, hp⟩

theorem sig_getInternal {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.getInternal]? = some sig ∧ sig.type = ImpureType.tobject := by
  have hb : { name := ``Array.getInternal, borrowed := ``Array.getInternalBorrowed,
              params := [(false, ImpureType.erased), (true, ImpureType.object),
                         (true, ImpureType.tobject), (false, ImpureType.erased)],
              ret := ImpureType.tobject, derived := [1], array := 1 } ∈ builtins := by
    simp [builtins]
  obtain ⟨sig, hs, ht, -⟩ := hS.1 _ hb ``Array.getInternal (by simp)
  exact ⟨sig, hs, ht⟩

theorem sig_getInternalBorrowed {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.getInternalBorrowed]? = some sig ∧
      sig.type = ImpureType.tobject ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (true, ImpureType.object),
         (true, ImpureType.tobject), (false, ImpureType.erased)] := by
  have hb : { name := ``Array.getInternal, borrowed := ``Array.getInternalBorrowed,
              params := [(false, ImpureType.erased), (true, ImpureType.object),
                         (true, ImpureType.tobject), (false, ImpureType.erased)],
              ret := ImpureType.tobject, derived := [1], array := 1 } ∈ builtins := by
    simp [builtins]
  obtain ⟨sig, hs, ht, hp⟩ := hS.1 _ hb ``Array.getInternalBorrowed (by simp)
  exact ⟨sig, hs, ht, hp⟩

theorem sig_uget {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.uget]? = some sig ∧ sig.type = ImpureType.tobject := by
  have hb : { name := ``Array.uget, borrowed := ``Array.ugetBorrowed,
              params := [(false, ImpureType.erased), (true, ImpureType.object),
                         (false, ImpureType.usize), (false, ImpureType.erased)],
              ret := ImpureType.tobject, derived := [1], array := 1 } ∈ builtins := by
    simp [builtins]
  obtain ⟨sig, hs, ht, -⟩ := hS.1 _ hb ``Array.uget (by simp)
  exact ⟨sig, hs, ht⟩

theorem sig_ugetBorrowed {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.ugetBorrowed]? = some sig ∧
      sig.type = ImpureType.tobject ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (true, ImpureType.object),
         (false, ImpureType.usize), (false, ImpureType.erased)] := by
  have hb : { name := ``Array.uget, borrowed := ``Array.ugetBorrowed,
              params := [(false, ImpureType.erased), (true, ImpureType.object),
                         (false, ImpureType.usize), (false, ImpureType.erased)],
              ret := ImpureType.tobject, derived := [1], array := 1 } ∈ builtins := by
    simp [builtins]
  obtain ⟨sig, hs, ht, hp⟩ := hS.1 _ hb ``Array.ugetBorrowed (by simp)
  exact ⟨sig, hs, ht, hp⟩

theorem sig_set {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.set]? = some sig ∧ sig.type = ImpureType.object := by
  have hb : { name := ``Array.set,
              params := [(false, ImpureType.erased), (false, ImpureType.object),
                         (true, ImpureType.tobject), (false, ImpureType.tobject),
                         (false, ImpureType.erased)],
              ret := ImpureType.object } ∈ extraBuiltins := by
    simp [extraBuiltins]
  obtain ⟨sig, hs, ht, -⟩ := hS.2 _ hb
  exact ⟨sig, hs, ht⟩

theorem sig_uset {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.uset]? = some sig ∧ sig.type = ImpureType.object := by
  have hb : { name := ``Array.uset,
              params := [(false, ImpureType.erased), (false, ImpureType.object),
                         (false, ImpureType.usize), (false, ImpureType.tobject),
                         (false, ImpureType.erased)],
              ret := ImpureType.object } ∈ extraBuiltins := by
    simp [extraBuiltins]
  obtain ⟨sig, hs, ht, -⟩ := hS.2 _ hb
  exact ⟨sig, hs, ht⟩

theorem sig_setExclusiveNoDec {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.setExclusiveNoDec]? = some sig ∧
      sig.type = ImpureType.object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.object),
         (true, ImpureType.tobject), (false, ImpureType.tobject),
         (false, ImpureType.erased)] := by
  have hb : { name := ``Array.setExclusiveNoDec,
              params := [(false, ImpureType.erased), (false, ImpureType.object),
                         (true, ImpureType.tobject), (false, ImpureType.tobject),
                         (false, ImpureType.erased)],
              ret := ImpureType.object } ∈ extraBuiltins := by
    simp [extraBuiltins]
  obtain ⟨sig, hs, ht, hp⟩ := hS.2 _ hb
  exact ⟨sig, hs, ht, hp⟩

theorem sig_usetExclusiveNoDec {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.usetExclusiveNoDec]? = some sig ∧
      sig.type = ImpureType.object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.object),
         (false, ImpureType.usize), (false, ImpureType.tobject),
         (false, ImpureType.erased)] := by
  have hb : { name := ``Array.usetExclusiveNoDec,
              params := [(false, ImpureType.erased), (false, ImpureType.object),
                         (false, ImpureType.usize), (false, ImpureType.tobject),
                         (false, ImpureType.erased)],
              ret := ImpureType.object } ∈ extraBuiltins := by
    simp [extraBuiltins]
  obtain ⟨sig, hs, ht, hp⟩ := hS.2 _ hb
  exact ⟨sig, hs, ht, hp⟩

theorem val_hasTy_erased : Heap.Val.HasTy ImpureType.erased .erased := rfl

theorem val_hasTy_object (a : Addr) : Heap.Val.HasTy ImpureType.object (.ptr a) := ⟨a, rfl⟩

theorem val_hasTy_tobject {v : Val} (h : v.isObj = true) : Heap.Val.HasTy ImpureType.tobject v := h

theorem val_hasTy_usize (u : USizeVal) : Heap.Val.HasTy ImpureType.usize (.scalar ⟨.usize, u⟩) := by
  have : ScalarTy.ofExpr? ImpureType.usize = some .usize := rfl
  exact Heap.Val.hasTy_scalar this

theorem evalArgs_4 (ρ : Heap.ValEnv) (a b : FVarId) :
    ρ.evalArgs #[.erased, .fvar a, .fvar b, .erased] =
      match ρ a, ρ b with
      | some va, some vb => some [.erased, va, vb, .erased]
      | _, _ => none := by
  simp only [Heap.ValEnv.evalArgs, Heap.ValEnv.evalArg, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases ρ a <;> cases ρ b <;> rfl

theorem evalArgs_5 (ρ : Heap.ValEnv) (a b c : FVarId) :
    ρ.evalArgs #[.erased, .fvar a, .fvar b, .fvar c, .erased] =
      match ρ a, ρ b, ρ c with
      | some va, some vb, some vc => some [.erased, va, vb, vc, .erased]
      | _, _, _ => none := by
  simp only [Heap.ValEnv.evalArgs, Heap.ValEnv.evalArg, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases ρ a <;> cases ρ b <;> cases ρ c <;> rfl

theorem evalArgs_2 (ρ : Heap.ValEnv) (a : FVarId) :
    ρ.evalArgs #[.erased, .fvar a] =
      match ρ a with
      | some va => some [.erased, va]
      | none => none := by
  simp only [Heap.ValEnv.evalArgs, Heap.ValEnv.evalArg, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases ρ a <;> rfl

end BuiltinHelp

/-! ## Heap-level refinement of `ExchStep` and `ExchRel` -/

open BuiltinHelp HeapAlg in
/-- Common Heap-level refinement helper for both `plain` and `placeholder` `ExchStep`s. -/
private theorem exch_core_heapWp
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap)
    {Δ₀ : Heap.Env} {J : Heap.JEnv} {ρ : Heap.ValEnv} {t : Impure.Trace} {Q : Heap.Post}
    {arr : FVarId} {read write : LetDecl .impure} {placeholder? : Option (LetDecl .impure)}
    {rest : Code .impure} {natIndex : Bool} {xs i v : FVarId} {bn : Name} {σ : Heap.State}
    (hget : read.value = .fap (if natIndex then ``Array.getInternal else ``Array.uget)
      #[.erased, .fvar xs, .fvar i, .erased])
    (hph : ∀ d, placeholder? = some d → ∃ info : CtorInfo, d.value = .ctor info #[] ∧ info.isScalar = true)
    (hput : write.value = .fap (if natIndex then ``Array.set else ``Array.uset)
      #[.erased, .fvar xs, .fvar i, .fvar v, .erased])
    (hxs_read : xs ≠ read.fvarId) (hi_read : i ≠ read.fvarId)
    (hph_ne : ∀ d, placeholder? = some d → xs ≠ d.fvarId ∧ i ≠ d.fvarId ∧ arr ≠ d.fvarId)
    (harr_i : arr ≠ i) (harr_v : arr ≠ v) (harr_read : arr ≠ read.fvarId) (harr_write : arr ≠ write.fvarId)
    (harr_rest : ¬ Code.fv rest arr)
    (hwp : Heap.Code.Wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) J ρ t Q
      (.let read (match placeholder? with | some d => .let d (.let write rest) | none => .let write rest)) σ) :
    Heap.Code.Wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) J ρ t Q
      (.let ⟨arr, bn, write.type, .fap ``Array.ensureExclusive #[.erased, .fvar xs]⟩
        (.let { read with value := (.fap (exchGetB natIndex) #[.erased, .fvar arr, .fvar i, .erased]) }
          (match placeholder? with
           | some d =>
             .let d (.let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) } rest)
           | none =>
             .let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) } rest))) σ := by
  let S : Sigs := fun f => sigsMap[f]?
  let Δ : Heap.Env := Heap.Env.withBuiltins Δ₀
  rw [Heap.Code.Wp.let_iff] at hwp
  simp only [hget, Heap.LetValue.wp, evalArgs_4, Option.Holds_bind] at hwp
  cases hρxs : ρ xs with
  | none => simp [hρxs] at hwp
  | some xsv =>
    cases hρi : ρ i with
    | none => simp [hρxs, hρi] at hwp
    | some iv =>
      simp only [hρxs, hρi, Option.some.injEq, exists_eq_left', Option.Holds_some] at hwp
      obtain ⟨_, Pget, hPget, hKget⟩ := hwp
      let body : Code .impure := match placeholder? with | some d => .let d (.let write rest) | none => .let write rest
      have hget_ext :
          ∃ a rc ys idx old σ₁,
            xsv = .ptr a ∧
            (if natIndex then iv = .box idx else ∃ u : USizeVal, iv = .scalar ⟨.usize, u⟩ ∧ idx = u.toNat) ∧
            σ.heap a = some ⟨rc, .arr ys⟩ ∧
            (rc = 1 → Heap.Val.ptr a ∉ ys) ∧
            ys[idx]? = some old ∧
            old.isObj = true ∧
            σ.inc? old 1 true false = some σ₁ ∧
            Pget [] old σ₁ ∧
            old.HasTy read.type ∧
            Heap.Code.Wp S Δ J (ρ.set read.fvarId old) t Q body σ₁ := by
        cases natIndex
        · rw [ite_eq_right Bool.false_ne_true] at hPget
          rw [withBuiltins_uget] at hPget
          cases xsv with
          | ptr a =>
            cases iv with
            | scalar sv =>
              rcases sv with ⟨st, u⟩
              cases st <;> try exact hPget.elim
              obtain ⟨rc, ys, old, σ₁, hha, hnl, hyi, ho, hinc, hP⟩ := hPget
              obtain ⟨sig, hsig, hty⟩ := sig_uget hS
              have hcont := hKget [] old σ₁ hP fun rt hrt => by
                simp only [Bool.false_eq_true, ↓reduceIte, Sigs.ret, hsig, Option.map_some,
                  Option.some.injEq] at hrt
                rw [← hrt, hty]; exact ho
              simp only [List.append_nil] at hcont
              exact ⟨a, rc, ys, u.toNat, old, σ₁, rfl, ⟨u, rfl, rfl⟩, hha, hnl, hyi, ho, hinc, hP, hcont.1,
                by rcases placeholder? with _ | d <;> exact hcont.2⟩
            | _ => exact hPget.elim
          | _ => exact hPget.elim
        · rw [ite_eq_left rfl] at hPget
          rw [withBuiltins_getInternal] at hPget
          cases xsv with
          | ptr a =>
            cases iv with
            | box idx =>
              obtain ⟨rc, ys, old, σ₁, hha, hnl, hyi, ho, hinc, hP⟩ := hPget
              obtain ⟨sig, hsig, hty⟩ := sig_getInternal hS
              have hcont := hKget [] old σ₁ hP fun rt hrt => by
                simp only [↓reduceIte, Sigs.ret, hsig, Option.map_some, Option.some.injEq] at hrt
                rw [← hrt, hty]; exact ho
              simp only [List.append_nil] at hcont
              exact ⟨a, rc, ys, idx, old, σ₁, rfl, rfl, hha, hnl, hyi, ho, hinc, hP, hcont.1,
                by rcases placeholder? with _ | d <;> exact hcont.2⟩
            | _ => exact hPget.elim
          | _ => exact hPget.elim
      obtain ⟨a, rc, ys, idx, old, σ₁, rfl, hiv, hha, hnl, hyi, ho, hinc, _, hty_read, hwp_mid⟩ := hget_ext
      have hmid_ext :
          ∃ ρ₂ : Heap.ValEnv,
            (match placeholder? with
             | some d => ∃ info : CtorInfo, d.value = .ctor info #[] ∧ info.isScalar = true ∧
                 (Heap.Val.box info.cidx).HasTy d.type ∧ ρ₂ = (ρ.set read.fvarId old).set d.fvarId (.box info.cidx)
             | none => ρ₂ = ρ.set read.fvarId old) ∧
            Heap.Code.Wp S Δ J ρ₂ t Q (.let write rest) σ₁ := by
        rcases placeholder? with _ | d
        · exact ⟨ρ.set read.fvarId old, rfl, hwp_mid⟩
        · obtain ⟨info, hdval, hsc⟩ := hph d rfl
          have hzero : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 := by
            simp [CtorInfo.isScalar, CtorInfo.isRef] at hsc; omega
          rw [Heap.Code.Wp.let_iff] at hwp_mid
          simp only [hdval, Heap.LetValue.wp, Heap.ValEnv.evalArgs,
            List.mapM_nil, Option.pure_def, Option.Holds_bind, Option.some.injEq,
            exists_eq_left', Option.Holds_some,
            hzero.1, hzero.2.1, hzero.2.2, and_self, ↓reduceIte, true_and] at hwp_mid
          exact ⟨(ρ.set read.fvarId old).set d.fvarId (.box info.cidx),
            ⟨info, hdval, hsc, hwp_mid.1, rfl⟩, hwp_mid.2⟩
      obtain ⟨ρ₂, hρ₂_eq, hwp_write⟩ := hmid_ext
      have hρ₂_xs : ρ₂ xs = some (.ptr a) := by
        rcases placeholder? with _ | d
        · rw [hρ₂_eq, Heap.ValEnv.set_ne _ _ hxs_read, hρxs]
        · obtain ⟨_, _, _, _, rfl⟩ := hρ₂_eq
          rw [Heap.ValEnv.set_ne _ _ (hph_ne d rfl).1, Heap.ValEnv.set_ne _ _ hxs_read, hρxs]
      have hρ₂_i : ρ₂ i = some iv := by
        rcases placeholder? with _ | d
        · rw [hρ₂_eq, Heap.ValEnv.set_ne _ _ hi_read, hρi]
        · obtain ⟨_, _, _, _, rfl⟩ := hρ₂_eq
          rw [Heap.ValEnv.set_ne _ _ (hph_ne d rfl).2.1, Heap.ValEnv.set_ne _ _ hi_read, hρi]
      rw [Heap.Code.Wp.let_iff] at hwp_write
      simp only [hput, Heap.LetValue.wp, evalArgs_5, hρ₂_xs, hρ₂_i, Option.Holds_bind] at hwp_write
      cases hρ₂v : ρ₂ v with
      | none => simp [hρ₂v] at hwp_write
      | some vv =>
        simp only [hρ₂v, Option.some.injEq, exists_eq_left', Option.Holds_some] at hwp_write
        obtain ⟨_, Pput, hPput, hKput⟩ := hwp_write
        have hput_ext :
            vv.isObj = true ∧
            Heap.EnsureExclusive a σ₁ fun a' ys' σ₂ =>
              ∃ old', ys'[idx]? = some old' ∧
                ∃ σ₄, DecAll (σ₂.set a' ⟨1, .arr (ys'.set idx vv)⟩) [old'] σ₄ ∧
                  (Heap.Val.ptr a').HasTy write.type ∧
                  Heap.Code.Wp S Δ J (ρ₂.set write.fvarId (.ptr a')) t Q rest σ₄ := by
          cases natIndex
          · obtain ⟨u, rfl, rfl⟩ := hiv
            rw [ite_eq_right Bool.false_ne_true] at hPput
            rw [show Δ ``Array.uset = arrayUsetHeap from withBuiltins_uset Δ₀] at hPput
            obtain ⟨hvobj, rc₁, ys₁, hha₁, hnl₁, hall₁, hbody₁⟩ := hPput
            obtain ⟨sig, hsig, hty⟩ := sig_uset hS
            have liftK : ∀ a' σ₄, Pput [] (.ptr a') σ₄ →
                (Heap.Val.ptr a').HasTy write.type ∧
                Heap.Code.Wp S Δ J (ρ₂.set write.fvarId (.ptr a')) t Q rest σ₄ := fun a' σ₄ hP => by
              have hc := hKput [] (.ptr a') σ₄ hP fun rt hrt => by
                simp only [Bool.false_eq_true, ↓reduceIte, S, Sigs.ret, hsig, Option.map_some,
                  Option.some.injEq] at hrt
                rw [← hrt, hty]; exact ⟨a', rfl⟩
              simpa only [List.append_nil] using hc
            refine ⟨hvobj, rc₁, ys₁, hha₁, hnl₁, hall₁, ?_⟩
            by_cases hrc₁ : rc₁ = 1
            · simp only [hrc₁, ↓reduceIte] at hbody₁
              simp only [hrc₁, ↓reduceIte]
              obtain ⟨old', hold', σ₄, hdec, hP⟩ := hbody₁
              exact ⟨old', hold', σ₄, hdec, liftK _ _ hP⟩
            · simp only [hrc₁, ↓reduceIte] at hbody₁
              simp only [hrc₁, ↓reduceIte]
              obtain ⟨σ₂, σ₃, h1, h2, h3⟩ := hbody₁
              refine ⟨σ₂, σ₃, h1, h2, fun a' ha' => ?_⟩
              obtain ⟨old', hold', σ₄, hdec, hP⟩ := h3 a' ha'
              exact ⟨old', hold', σ₄, hdec, liftK _ _ hP⟩
          · subst hiv
            rw [ite_eq_left rfl] at hPput
            rw [show Δ ``Array.set = arraySetNatHeap from withBuiltins_set Δ₀] at hPput
            obtain ⟨hvobj, rc₁, ys₁, hha₁, hnl₁, hall₁, hbody₁⟩ := hPput
            obtain ⟨sig, hsig, hty⟩ := sig_set hS
            have liftK : ∀ a' σ₄, Pput [] (.ptr a') σ₄ →
                (Heap.Val.ptr a').HasTy write.type ∧
                Heap.Code.Wp S Δ J (ρ₂.set write.fvarId (.ptr a')) t Q rest σ₄ := fun a' σ₄ hP => by
              have hc := hKput [] (.ptr a') σ₄ hP fun rt hrt => by
                simp only [↓reduceIte, S, Sigs.ret, hsig, Option.map_some, Option.some.injEq] at hrt
                rw [← hrt, hty]; exact ⟨a', rfl⟩
              simpa only [List.append_nil] using hc
            refine ⟨hvobj, rc₁, ys₁, hha₁, hnl₁, hall₁, ?_⟩
            by_cases hrc₁ : rc₁ = 1
            · simp only [hrc₁, ↓reduceIte] at hbody₁
              simp only [hrc₁, ↓reduceIte]
              obtain ⟨old', hold', σ₄, hdec, hP⟩ := hbody₁
              exact ⟨old', hold', σ₄, hdec, liftK _ _ hP⟩
            · simp only [hrc₁, ↓reduceIte] at hbody₁
              simp only [hrc₁, ↓reduceIte]
              obtain ⟨σ₂, σ₃, h1, h2, h3⟩ := hbody₁
              refine ⟨σ₂, σ₃, h1, h2, fun a' ha' => ?_⟩
              obtain ⟨old', hold', σ₄, hdec, hP⟩ := h3 a' ha'
              exact ⟨old', hold', σ₄, hdec, liftK _ _ hP⟩
        obtain ⟨hvobj, hexcl₁⟩ := hput_ext
        have hexcl_rhs := arrayExchange_heap_comm hha hnl hyi ho hinc hexcl₁
        rw [Heap.Code.Wp.let_iff]
        simp only [Heap.LetValue.wp, evalArgs_2, hρxs, Option.Holds_bind, Option.some.injEq,
          exists_eq_left', Option.Holds_some]
        refine ⟨?_, fun t' r σ' => t' = [] ∧ ∃ a', r = .ptr a' ∧ σ'.heap a' = some ⟨1, .arr ys⟩ ∧
            (Heap.Val.ptr a').HasTy write.type ∧
            Heap.Code.Wp S Δ J (ρ₂.set write.fvarId (.ptr a')) t Q rest (σ'.set a' ⟨1, .arr (ys.set idx vv)⟩),
          ?_, ?_⟩
        · intro ps hps
          obtain ⟨sig, hsig, -, hparams⟩ := sig_ensureExclusive hS
          simp only [Sigs.params, hsig, Option.map_some, Option.some.injEq] at hps
          subst hps
          exact hasTys_2 hparams val_hasTy_erased (val_hasTy_object a)
        · rw [withBuiltins_ensureExclusive]
          obtain ⟨rc₀, ys₀, hha₀, hnl₀, hall₀, hbody₀⟩ := hexcl_rhs
          refine ⟨rc₀, ys₀, hha₀, hnl₀, hall₀, ?_⟩
          by_cases hrc₀ : rc₀ = 1
          · simp only [hrc₀, ↓reduceIte] at hbody₀
            simp only [hrc₀, ↓reduceIte]
            obtain ⟨h1, h2, h3⟩ := hbody₀
            exact ⟨trivial, a, rfl, h1, h2, h3⟩
          · simp only [hrc₀, ↓reduceIte] at hbody₀
            simp only [hrc₀, ↓reduceIte]
            obtain ⟨σ₂, σ₃, h1, h2, h3⟩ := hbody₀
            refine ⟨σ₂, σ₃, h1, h2, fun a' ha' => ?_⟩
            obtain ⟨h4, h5, h6⟩ := h3 a' ha'
            exact ⟨trivial, a', rfl, h4, h5, h6⟩
        · rintro _ _ σ_e ⟨rfl, a', rfl, hheap_e, hty_a', hwp_rest⟩ _
          simp only [List.append_nil]
          refine ⟨hty_a', ?_⟩
          rw [Heap.Code.Wp.let_iff]
          have hρarr_arr : (ρ.set arr (.ptr a')) arr = some (.ptr a') := by simp
          have hρarr_i : (ρ.set arr (.ptr a')) i = some iv := by
            rw [Heap.ValEnv.set_ne _ _ (Ne.symm harr_i), hρi]
          simp only [Heap.LetValue.wp, evalArgs_4, hρarr_arr, hρarr_i, Option.Holds_bind,
            Option.some.injEq, exists_eq_left', Option.Holds_some]
          refine ⟨?_, fun t' r σ' => t' = [] ∧ r = old ∧ σ' = σ_e, ?_, ?_⟩
          · intro ps hps
            cases natIndex
            · obtain ⟨u, rfl, rfl⟩ := hiv
              obtain ⟨sig, hsig, -, hparams⟩ := sig_ugetBorrowed hS
              simp only [exchGetB, Bool.false_eq_true, ↓reduceIte, Sigs.params, hsig,
                Option.map_some, Option.some.injEq] at hps
              subst hps
              exact hasTys_4 hparams val_hasTy_erased (val_hasTy_object a') (val_hasTy_usize u) val_hasTy_erased
            · subst hiv
              obtain ⟨sig, hsig, -, hparams⟩ := sig_getInternalBorrowed hS
              simp only [exchGetB, ↓reduceIte, Sigs.params, hsig, Option.map_some,
                Option.some.injEq] at hps
              subst hps
              exact hasTys_4 hparams val_hasTy_erased (val_hasTy_object a') (val_hasTy_tobject rfl) val_hasTy_erased
          · cases natIndex
            · obtain ⟨u, rfl, rfl⟩ := hiv
              simp only [exchGetB, Bool.false_eq_true, ↓reduceIte]
              rw [withBuiltins_ugetBorrowed]
              exact ⟨1, ys, old, hheap_e, hyi, ho, rfl, rfl, rfl⟩
            · subst hiv
              simp only [exchGetB, ↓reduceIte]
              rw [withBuiltins_getInternalBorrowed]
              exact ⟨1, ys, old, hheap_e, hyi, ho, rfl, rfl, rfl⟩
          · rintro _ _ σ_e' ⟨rfl, rfl, hσ_e'⟩ _
            rw [hσ_e']
            simp only [List.append_nil]
            refine ⟨hty_read, ?_⟩
            have hwrite_step : ∀ ρ₂' : Heap.ValEnv,
                ρ₂' = ρ₂.set arr (.ptr a') →
                Heap.Code.Wp S Δ J ρ₂' t Q
                  (.let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) } rest) σ_e := by
              intro ρ₂' hρ₂'
              rw [Heap.Code.Wp.let_iff]
              have hρ₂'_arr : ρ₂' arr = some (.ptr a') := by rw [hρ₂']; simp
              have hρ₂'_i : ρ₂' i = some iv := by rw [hρ₂', Heap.ValEnv.set_ne _ _ (Ne.symm harr_i), hρ₂_i]
              have hρ₂'_v : ρ₂' v = some vv := by rw [hρ₂', Heap.ValEnv.set_ne _ _ (Ne.symm harr_v), hρ₂v]
              simp only [Heap.LetValue.wp, evalArgs_5, hρ₂'_arr, hρ₂'_i, hρ₂'_v,
                Option.Holds_bind, Option.some.injEq, exists_eq_left', Option.Holds_some]
              refine ⟨?_, fun t' r σ' => t' = [] ∧ r = .ptr a' ∧ σ' = σ_e.set a' ⟨1, .arr (ys.set idx vv)⟩,
                ?_, ?_⟩
              · intro ps hps
                cases natIndex
                · obtain ⟨u, rfl, rfl⟩ := hiv
                  obtain ⟨sig, hsig, -, hparams⟩ := sig_usetExclusiveNoDec hS
                  simp only [exchPutNoDec, Bool.false_eq_true, ↓reduceIte, S, Sigs.params, hsig,
                    Option.map_some, Option.some.injEq] at hps
                  subst hps
                  exact hasTys_5 hparams val_hasTy_erased (val_hasTy_object a') (val_hasTy_usize u)
                    (val_hasTy_tobject hvobj) val_hasTy_erased
                · subst hiv
                  obtain ⟨sig, hsig, -, hparams⟩ := sig_setExclusiveNoDec hS
                  simp only [exchPutNoDec, ↓reduceIte, S, Sigs.params, hsig, Option.map_some,
                    Option.some.injEq] at hps
                  subst hps
                  exact hasTys_5 hparams val_hasTy_erased (val_hasTy_object a') (val_hasTy_tobject rfl)
                    (val_hasTy_tobject hvobj) val_hasTy_erased
              · have hidx_lt : idx < ys.length := (List.getElem?_eq_some_iff.1 hyi).1
                cases natIndex
                · obtain ⟨u, rfl, rfl⟩ := hiv
                  simp only [exchPutNoDec, Bool.false_eq_true, ↓reduceIte]
                  rw [show Δ ``Array.usetExclusiveNoDec = arrayUsetExclusiveNoDecHeap from withBuiltins_usetExclusiveNoDec Δ₀]
                  exact ⟨hvobj, ys, hheap_e, hidx_lt, rfl, rfl, rfl⟩
                · subst hiv
                  simp only [exchPutNoDec, ↓reduceIte]
                  rw [show Δ ``Array.setExclusiveNoDec = arraySetExclusiveNoDecHeap from withBuiltins_setExclusiveNoDec Δ₀]
                  exact ⟨hvobj, ys, hheap_e, hidx_lt, rfl, rfl, rfl⟩
              · rintro _ _ σ_f ⟨rfl, rfl, hσ_f⟩ _
                rw [hσ_f]
                simp only [List.append_nil]
                refine ⟨hty_a', ?_⟩
                rw [hρ₂', Heap.ValEnv.set_comm ρ₂ harr_write]
                exact (Heap.Code.Wp.set_of_not_fv harr_rest (.ptr a')).2 hwp_rest
            rcases placeholder? with _ | d
            · exact hwrite_step _ (by rw [hρ₂_eq, Heap.ValEnv.set_comm ρ harr_read])
            · obtain ⟨info, hdval, hsc, hty_d, hρ₂_d⟩ := hρ₂_eq
              have hzero : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 := by
                simp [CtorInfo.isScalar, CtorInfo.isRef] at hsc; omega
              rw [Heap.Code.Wp.let_iff]
              simp only [hdval, Heap.LetValue.wp, Heap.ValEnv.evalArgs,
                List.mapM_nil, Option.pure_def, Option.Holds_bind, Option.some.injEq,
                exists_eq_left', Option.Holds_some,
                hzero.1, hzero.2.1, hzero.2.2, and_self, ↓reduceIte, true_and]
              refine ⟨hty_d, hwrite_step _ ?_⟩
              rw [hρ₂_d, Heap.ValEnv.set_comm ρ harr_read, Heap.ValEnv.set_comm _ (hph_ne d rfl).2.2]

theorem ExchStep.heapWp
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap)
    {Δ₀ : Heap.Env} {J : Heap.JEnv} {ρ : Heap.ValEnv} {t : Impure.Trace} {Q : Heap.Post}
    {arr : FVarId} {lhs rhs : Code .impure} {σ : Heap.State}
    (hstep : ExchStep arr lhs rhs)
    (hhyg : Code.Hygienic lhs)
    (harr_fv : ¬ Code.fv lhs arr)
    (harr_b : arr ∉ Code.binders lhs)
    (hwp : Heap.Code.Wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) J ρ t Q lhs σ) :
    Heap.Code.Wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) J ρ t Q rhs σ := by
  cases hstep with
  | @plain read write rest natIndex xs i v bn hget hput hv =>
    have hfv_xs : Code.fv (.let read (.let write rest)) xs := by
      simp [Code.fv, LetValue.fv, hget]
    have hfv_i : Code.fv (.let read (.let write rest)) i := by
      simp [Code.fv, LetValue.fv, hget]
    have hfv_v : Code.fv (.let read (.let write rest)) v := by
      simp [Code.fv, LetValue.fv, hput, hv]
    have hxs_read : xs ≠ read.fvarId := fun he => hhyg.2 xs (.inl hfv_xs) (by simp [Code.binders, he])
    have hi_read : i ≠ read.fvarId := fun he => hhyg.2 i (.inl hfv_i) (by simp [Code.binders, he])
    have harr_i : arr ≠ i := fun he => harr_fv (he ▸ hfv_i)
    have harr_v : arr ≠ v := fun he => harr_fv (he ▸ hfv_v)
    have harr_read : arr ≠ read.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_write : arr ≠ write.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_rest : ¬ Code.fv rest arr := fun h =>
      harr_fv (.inr ⟨harr_read, .inr ⟨harr_write, h⟩⟩)
    exact exch_core_heapWp (placeholder? := none) hS hget nofun hput
      hxs_read hi_read nofun harr_i harr_v harr_read harr_write harr_rest hwp
  | @placeholder read d write rest info natIndex xs i v bn hget hd hsc hput hv =>
    have hfv_xs : Code.fv (.let read (.let d (.let write rest))) xs := by
      simp [Code.fv, LetValue.fv, hget]
    have hfv_i : Code.fv (.let read (.let d (.let write rest))) i := by
      simp [Code.fv, LetValue.fv, hget]
    have hxs_read : xs ≠ read.fvarId := fun he => hhyg.2 xs (.inl hfv_xs) (by simp [Code.binders, he])
    have hi_read : i ≠ read.fvarId := fun he => hhyg.2 i (.inl hfv_i) (by simp [Code.binders, he])
    have hxs_d : xs ≠ d.fvarId := fun he => hhyg.2 xs (.inl hfv_xs) (by simp [Code.binders, he])
    have hi_d : i ≠ d.fvarId := fun he => hhyg.2 i (.inl hfv_i) (by simp [Code.binders, he])
    have harr_i : arr ≠ i := fun he => harr_fv (he ▸ hfv_i)
    have harr_read : arr ≠ read.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_d : arr ≠ d.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_write : arr ≠ write.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_v : arr ≠ v := by
      intro he; subst he
      by_cases hvd : arr = d.fvarId
      · exact harr_d hvd
      · exact harr_fv (.inr ⟨hv, .inr ⟨hvd, .inl (by simp [LetValue.fv, hput])⟩⟩)
    have harr_rest : ¬ Code.fv rest arr := fun h =>
      harr_fv (.inr ⟨harr_read, .inr ⟨harr_d, .inr ⟨harr_write, h⟩⟩⟩)
    exact exch_core_heapWp (placeholder? := some d) hS hget
      (fun d' hd' => by cases hd'; exact ⟨info, hd, hsc⟩) hput
      hxs_read hi_read (fun d' hd' => by cases hd'; exact ⟨hxs_d, hi_d, harr_d⟩)
      harr_i harr_v harr_read harr_write harr_rest hwp

mutual

theorem ExchRel.heapWp
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap)
    {Δ₀ : Heap.Env} :
    ∀ {g g' : NameGenerator} {c c' : Code .impure},
      ExchRel g g' c c' →
      Code.Hygienic c →
      Code.NGFreshAll g c →
      ∀ {J ρ t Q σ},
        Heap.Code.Wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) J ρ t Q c σ →
        Heap.Code.Wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) J ρ t Q c' σ
  | _, _, _, _, .refl, _, _, _, _, _, _, _, hw => hw
  | _, _, _, _, .let_ h, hhyg, hng, _, _, _, _, _, .let K hv hty hk =>
    .let K hv hty fun t' r σ' hK =>
      ExchRel.heapWp hS h hhyg.let_cont hng.let_cont (hk t' r σ' hK)
  | _, _, _, _, .letExch (g₁ := g₁) (decl := decl) (k' := k') hk hstep, hhyg, hng, J, ρ, t, Q, σ, hw => by
    have hw' : Heap.Code.Wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) J ρ t Q (.let decl k') σ := by
      cases hw with
      | «let» K hv hty hk' =>
        exact .let K hv hty fun t' r σ' hK =>
          ExchRel.heapWp hS hk hhyg.let_cont hng.let_cont (hk' t' r σ' hK)
    have hhyg' : Code.Hygienic (.let decl k') := (ExchRel.let_ hk).hygienic hhyg hng
    have harr_fv : ¬ Code.fv (.let decl k') ⟨g₁.curr⟩ := fun hfv =>
      hng.2 ⟨g₁.curr⟩ (.inl ((ExchRel.let_ hk).fv _ hfv)) ((GenRange.curr g₁).genFrom.mono hk.ngle)
    have harr_b : ⟨g₁.curr⟩ ∉ Code.binders (.let decl k') := fun hm => by
      rcases List.mem_cons.1 hm with he | hk'm
      · exact hng.1.not_genRange hk.ngle List.mem_cons_self (he ▸ GenRange.curr g₁)
      · rcases hk.binders_mem _ hk'm with hkm | hrg
        · exact hng.1.not_genRange hk.ngle (List.mem_cons_of_mem _ hkm) (GenRange.curr g₁)
        · exact hrg.disj (Nat.le_refl _) (GenRange.curr g₁)
    exact hstep.heapWp hS hhyg' harr_fv harr_b hw'
  | _, _, _, _, .jp (decl := ⟨j, bn, ps, ty, body⟩) h1 h2, hhyg, hng, _, _, _, _, _, hw =>
    Heap.Code.Wp.jp_of_refine
      (fun _ _ _ _ _ _ hb => ExchRel.heapWp hS h1 hhyg.jp_value hng.jp_value hb)
      (fun _ hk => ExchRel.heapWp hS h2 hhyg.jp_cont (hng.jp_cont.mono h1.ngle) hk)
      hw
  | _, _, _, _, .cases h, hhyg, hng, _, _, _, _, _, hw =>
    Heap.Code.Wp.cases_of_altsRel
      (AltsExchRel.heapWp_all hS h
        (fun a ha => hhyg.alt (Array.mem_toList_iff.1 ha))
        (fun a ha => hng.alt (Array.mem_toList_iff.1 ha)))
      (fun _ _ hR hwk => hR _ _ _ _ _ hwk) hw
  | _, _, _, _, .inc h, hhyg, hng, _, _, _, _, _, .inc hx hs hk =>
    .inc hx hs (ExchRel.heapWp hS h
      (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
      (hng.cont rfl (fun _ => .inr) (fun _ => id)) hk)
  | _, _, _, _, .dec h, hhyg, hng, _, _, _, _, _, .dec K hx hd hk =>
    .dec K hx hd fun σ' hK =>
      ExchRel.heapWp hS h
        (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
        (hng.cont rfl (fun _ => .inr) (fun _ => id)) (hk σ' hK)
  | _, _, _, _, .del h, hhyg, hng, _, _, _, _, _, .delBox hx hk =>
    .delBox hx (ExchRel.heapWp hS h
      (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
      (hng.cont rfl (fun _ => .inr) (fun _ => id)) hk)
  | _, _, _, _, .del h, hhyg, hng, _, _, _, _, _, .delPtr hx ha hk =>
    .delPtr hx ha (ExchRel.heapWp hS h
      (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
      (hng.cont rfl (fun _ => .inr) (fun _ => id)) hk)
  | _, _, _, _, .oset h, hhyg, hng, _, _, _, _, _, .oset hx hy hs hk =>
    .oset hx hy hs (ExchRel.heapWp hS h
      (hhyg.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id))
      (hng.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id)) hk)
  | _, _, _, _, .uset h, hhyg, hng, _, _, _, _, _, .uset hx hy hs hk =>
    .uset hx hy hs (ExchRel.heapWp hS h
      (hhyg.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id))
      (hng.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id)) hk)
  | _, _, _, _, .sset h, hhyg, hng, _, _, _, _, _, .sset hx hy ht hs hk =>
    .sset hx hy ht hs (ExchRel.heapWp hS h
      (hhyg.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id))
      (hng.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id)) hk)
  | _, _, _, _, .setTag h, hhyg, hng, _, _, _, _, _, .setTag hx hs hk =>
    .setTag hx hs (ExchRel.heapWp hS h
      (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
      (hng.cont rfl (fun _ => .inr) (fun _ => id)) hk)

theorem AltsExchRel.heapWp_all
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap)
    {Δ₀ : Heap.Env} :
    ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
      AltsExchRel g g' as as' →
      (∀ a ∈ as, Code.Hygienic a.getCode) →
      (∀ a ∈ as, Code.NGFreshAll g a.getCode) →
      AltsRel (fun _ k k' => ∀ J ρ t Q σ,
        Heap.Code.Wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) J ρ t Q k σ →
        Heap.Code.Wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) J ρ t Q k' σ) as as'
  | _, _, _, _, .nil, _, _ => trivial
  | _, _, _, _, .ctor h1 h2, hhyg, hng =>
    ⟨⟨rfl, fun _ _ _ _ _ hw => ExchRel.heapWp hS h1 (hhyg _ List.mem_cons_self) (hng _ List.mem_cons_self) hw⟩,
      AltsExchRel.heapWp_all hS h2 (fun a ha => hhyg a (List.mem_cons_of_mem _ ha))
        (fun a ha => (hng a (List.mem_cons_of_mem _ ha)).mono h1.ngle)⟩
  | _, _, _, _, .default h1 h2, hhyg, hng =>
    ⟨fun _ _ _ _ _ hw => ExchRel.heapWp hS h1 (hhyg _ List.mem_cons_self) (hng _ List.mem_cons_self) hw,
      AltsExchRel.heapWp_all hS h2 (fun a ha => hhyg a (List.mem_cons_of_mem _ ha))
        (fun a ha => (hng a (List.mem_cons_of_mem _ ha)).mono h1.ngle)⟩

end

theorem DeclExchRel.heapWp
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap)
    {Δ₀ : Heap.Env} {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (hwf : Decl.WF d) (hng : NGenFresh g d)
    {args : List Heap.Val} {t : Impure.Trace} {σ : Heap.State} {Q : Heap.Post}
    (hwp : Heap.Decl.wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) d args t σ Q) :
    Heap.Decl.wp (fun f => sigsMap[f]?) (Heap.Env.withBuiltins Δ₀) d' args t σ Q := by
  unfold Heap.Decl.wp at hwp ⊢
  rw [hr.params, hr.type, hr.name]
  refine ⟨hwp.1, ?_⟩
  have hv := hr.value
  have h2 := hwp.2
  cases hd : d.value <;> cases hd' : d'.value <;> simp only [hd, hd'] at hv h2 ⊢
  case code.code => exact hv.heapWp hS (hwf.hygienic hd) (Code.NGFreshAll.of_decl hwf hng hd) h2
  case extern.extern => exact h2

/-! ## Top-level theorem for `exchDecls` -/

theorem exchDecls_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : exchDecls d ctx s = .ok (d', s'))
    (hwf : Decls.WF d)
    (htk : ∀ x ∈ d, Decl.ImpureTypesKnown x)
    (hng : ∀ x ∈ d, NGenFresh s.ngen x) :
    Decls.WF d' ∧
    (∀ x ∈ d', Decl.ImpureTypesKnown x) ∧
    StoreEq s s' ∧
    NGLe s.ngen s'.ngen ∧
    (∀ x ∈ d', NGenFresh s'.ngen x) ∧
    d'.toList.map (fun x => (x.name, x.params, x.type)) =
      d.toList.map (fun x => (x.name, x.params, x.type)) ∧
    (∀ x ∈ d, ∃ x' ∈ d', x'.name = x.name) ∧
    (BuiltinSigsAgree s.impureSigs →
      ∀ Δ₀, Heap.ModuleOk s.sigs (Heap.Env.withBuiltins Δ₀) d →
        Heap.ModuleOk s.sigs (Heap.Env.withBuiltins Δ₀) d') := by
  obtain ⟨r, s₁, hrun, hrel, hst⟩ :=
    CompilerM.run_of_triple (exchDecls_spec d s s.ngen) (ctx := ctx) ⟨StoreEq.refl s, rfl⟩
  rw [h] at hrun; cases hrun
  refine ⟨?_, ?_, hst, hrel.ngle, ?_, hrel.sigs, ?_, ?_⟩
  · refine ⟨by rw [hrel.names]; exact hwf.namesNodup, fun x' hx' => ?_⟩
    obtain ⟨g₁, g₂, x, hx, hle1, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
    have hxd : x ∈ d := Array.mem_toList_iff.1 hx
    exact hr.wf (hwf.decls x hxd) (NGenFresh.mono (hng x hxd) hle1)
  · intro x' hx'
    obtain ⟨_, _, x, hx, _, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
    exact hr.impureTypesKnown (htk x (Array.mem_toList_iff.1 hx))
  · intro x' hx'
    obtain ⟨g₁, g₂, x, hx, hle1, hle2, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
    have hxd : x ∈ d := Array.mem_toList_iff.1 hx
    exact NGenFresh.mono (hr.ngenFresh (NGenFresh.mono (hng x hxd) hle1)) hle2
  · intro x hx
    obtain ⟨x', hx', hn⟩ := hrel.mem_left (Array.mem_toList_iff.2 hx)
    exact ⟨x', Array.mem_toList_iff.1 hx', hn⟩
  · intro hS Δ₀ hok
    refine ⟨fun x' hx' args t σ Q hΔ => ?_, fun x' hx' => ?_⟩
    · obtain ⟨g₁, g₂, x, hx, hle1, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
      have hxd : x ∈ d := Array.mem_toList_iff.1 hx
      have hwp := hok.1 x hxd args t σ Q (hr.name ▸ hΔ)
      exact hr.heapWp hS (hwf.decls x hxd) (NGenFresh.mono (hng x hxd) hle1) hwp
    · obtain ⟨_, _, x, hx, _, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
      obtain ⟨sig, hs, hag⟩ := hok.2 x (Array.mem_toList_iff.1 hx)
      exact ⟨sig, hr.name ▸ hs, hr.type ▸ hag.1, hr.params ▸ hag.2.1, hr.params ▸ hag.2.2⟩

end Lean.Compiler.LCNF.CoalSpec
