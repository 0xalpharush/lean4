module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.GrindAttr
import all Lean.Compiler.LCNF.Basic

/-!
Facts about `Code.SetsFollow`, `Code.setsAfter` and the coverage predicates `Code.CtorsCovered` and
`Code.ReuseCovered`: under `Code.SetsFollow`, the sets that `Code.setsAfter` sees after an
allocation are exactly those up to the next instruction of another kind.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- `c` starts with an `oset`, `sset` or `uset`. -/
def Code.isSet : Code .impure → Bool
  | .oset .. | .sset .. | .uset .. => true
  | .let ..
  | .jp ..
  | .cases ..
  | .jmp ..
  | .return ..
  | .unreach ..
  | .setTag ..
  | .inc ..
  | .dec ..
  | .del ..
  | .fun .. =>
    false

theorem Code.SetsFollow.not_isSet {c : Code .impure} (h : Code.SetsFollow none c)
    : Code.isSet c = false := by
  cases c <;> first | rfl | simp [Code.SetsFollow] at h

theorem Code.SetsFollow.of_not_isSet
    {o o' : Option FVarId} {c : Code .impure} (hc : Code.isSet c = false) (h : Code.SetsFollow o c)
    : Code.SetsFollow o' c := by
  cases c with
  | jp decl k => rcases decl; exact h
  | cases cs => rcases cs with ⟨_, _, _, ⟨_⟩⟩; exact h
  | _ => first | exact h | simp [Code.isSet] at hc

theorem Code.setsAfter_of_not_isSet {r : FVarId} {c : Code .impure} (hc : Code.isSet c = false)
    : Code.setsAfter r c = ([], []) := by
  cases c <;> first | rfl | simp [Code.isSet] at hc

theorem Code.setsFollow_let (o : Option FVarId) (decl : LetDecl .impure) (k : Code .impure)
    : Code.SetsFollow o (.let decl k)
      ↔ Code.SetsFollow (if LetValue.isAlloc decl.value then some decl.fvarId else none) k :=
  Iff.rfl

theorem Code.ctorsCovered_let (decl : LetDecl .impure) (k : Code .impure)
    : Code.CtorsCovered (.let decl k)
      ↔ (match decl.value with
          | .ctor info _ _ => ObjSetsCover decl.fvarId info k
          | _ => True)
        ∧ Code.CtorsCovered k :=
  Iff.rfl

theorem Code.reuseCovered_let (decl : LetDecl .impure) (k : Code .impure)
    : Code.ReuseCovered (.let decl k)
      ↔ (match decl.value with
          | .reuse _ info _ _ _ => ObjSetsCover decl.fvarId info k
          | _ => True)
        ∧ Code.ReuseCovered k :=
  Iff.rfl

theorem Code.setsAfter_oset {r x : FVarId} {i : Nat} {y : Arg .impure} {k : Code .impure} {h}
    : Code.setsAfter r (.oset x i y k h)
      = if x = r then ((Code.setsAfter r k).1.cons i, (Code.setsAfter r k).2) else ([], []) :=
  rfl

theorem Code.setsAfter_uset {r x y : FVarId} {i : Nat} {k : Code .impure} {h}
    : Code.setsAfter r (.uset x i y k h)
      = if x = r then ((Code.setsAfter r k).1.cons i, (Code.setsAfter r k).2) else ([], []) :=
  rfl

theorem Code.setsAfter_sset {r x y : FVarId} {i off : Nat} {ty : Expr} {k : Code .impure} {h}
    : Code.setsAfter r (.sset x i off y ty k h)
      = if x = r then (
          (Code.setsAfter r k).1,
          (Code.setsAfter r k).2.cons (off, (ScalarTy.ofExpr? ty).elim 0 (·.bytes))
        )
        else
          ([], []) :=
  rfl

theorem LetValue.isAlloc_ctor {info : CtorInfo} {as : Array (Arg .impure)} {h}
    : LetValue.isAlloc (.ctor info as h) = true :=
  rfl

theorem LetValue.isAlloc_reuse
    {w : FVarId} {info : CtorInfo} {u : Bool} {as : Array (Arg .impure)} {h}
    : LetValue.isAlloc (.reuse w info u as h) = true :=
  rfl

theorem LetValue.isAlloc_reset {n : Nat} {x : FVarId} {h}
    : LetValue.isAlloc (.reset n x h) = false :=
  rfl

/--
The form of `Code.ctorsCovered_let` for `grind`, which must not split a `match` on a `LetValue`.
-/
theorem Code.ctorsCovered_let_iff (decl : LetDecl .impure) (k : Code .impure)
    : Code.CtorsCovered (.let decl k)
      ↔ (∀ info as h, decl.value = .ctor info as h → ObjSetsCover decl.fvarId info k)
        ∧ Code.CtorsCovered k := by
  rw [Code.ctorsCovered_let]
  refine and_congr_left fun _ => ⟨fun h info as hi hv => by simpa [hv] using h, fun h => ?_⟩
  split <;> first | exact h _ _ _ ‹_› | trivial

theorem Code.reuseCovered_let_iff (decl : LetDecl .impure) (k : Code .impure)
    : Code.ReuseCovered (.let decl k)
      ↔ (∀ w info u as h, decl.value = .reuse w info u as h → ObjSetsCover decl.fvarId info k)
        ∧ Code.ReuseCovered k := by
  rw [Code.reuseCovered_let]
  refine and_congr_left fun _ => ⟨fun h w info u as hi hv => by simpa [hv] using h, fun h => ?_⟩
  split <;> first | exact h _ _ _ _ _ ‹_› | trivial

attribute [coverage]
  Code.SetsFollow Alts.SetsFollow Code.CtorsCovered Alts.CtorsCovered Code.ReuseCovered
  Alts.ReuseCovered Code.Stores Alts.Stores Code.RefDiscr Alts.RefDiscr Alts.HasRefCtor Code.isSet
attribute [coverage =]
  Code.setsAfter_oset Code.setsAfter_uset Code.setsAfter_sset LetValue.isAlloc_ctor
  LetValue.isAlloc_reuse LetValue.isAlloc_reset
attribute [coverage →] Code.SetsFollow.not_isSet
attribute [coverage .] Code.SetsFollow.of_not_isSet
attribute [coverage =] Code.setsAfter_of_not_isSet

theorem ObjSetsCover.congr
    {r : FVarId} {info : CtorInfo} {k k' : Code .impure}
    (he : Code.setsAfter r k' = Code.setsAfter r k) (h : ObjSetsCover r info k)
    : ObjSetsCover r info k' := by
  unfold ObjSetsCover at *; rw [he]; exact h

grind_pattern [coverage] ObjSetsCover.congr => ObjSetsCover r info k, ObjSetsCover r info k'

mutual

theorem Code.reuseCovered_of_letValuesNoMemory
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.ReuseCovered c
  | .let decl k, h => by
    rw [Code.reuseCovered_let]
    refine ⟨?_, Code.reuseCovered_of_letValuesNoMemory h.2⟩
    have h1 : LetValue.NoMemory decl.value := h.1
    revert h1
    split
    · intro h1; simp [LetValue.NoMemory, *] at h1
    · intro; trivial
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨Code.reuseCovered_of_letValuesNoMemory h.2.1, Code.reuseCovered_of_letValuesNoMemory h.2.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.reuseCovered_of_letValuesNoMemory h.2
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h =>
    Code.reuseCovered_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.reuseCovered_of_letValuesNoMemory
    : ∀ {alts : List (Alt .impure)}, Alts.LetValuesNoMemory alts → Alts.ReuseCovered alts
  | [], _ => trivial
  | .ctorAlt _ _ _ :: _, h
  | .default _ :: _, h
  | .alt _ _ _ _ :: _, h =>
    ⟨Code.reuseCovered_of_letValuesNoMemory h.1, Alts.reuseCovered_of_letValuesNoMemory h.2⟩

end

theorem Decl.reuseCovered_of_preRC {decl : Decl .impure} (h : Decl.PreRC decl)
    : Decl.ReuseCovered decl := by
  rw [Decl.preRC_iff] at h
  unfold Decl.ReuseCovered
  split <;> rename_i hv <;> simp only [hv] at h
  · exact Code.reuseCovered_of_letValuesNoMemory h.2
  · trivial

theorem Code.setsFollow_jp (o : Option FVarId) (decl : FunDecl .impure) (k : Code .impure)
    : Code.SetsFollow o (.jp decl k)
      ↔ Code.SetsFollow none decl.value ∧ Code.SetsFollow none k := by
  cases decl; rfl

theorem Code.ctorsCovered_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.CtorsCovered (.jp decl k) ↔ Code.CtorsCovered decl.value ∧ Code.CtorsCovered k := by
  cases decl; rfl

theorem Code.stores_jp (y : FVarId) (decl : FunDecl .impure) (k : Code .impure)
    : Code.Stores y (.jp decl k) ↔ Code.Stores y decl.value ∨ Code.Stores y k := by
  cases decl; rfl

theorem Code.refDiscr_jp (y : FVarId) (decl : FunDecl .impure) (k : Code .impure)
    : Code.RefDiscr y (.jp decl k) ↔ Code.RefDiscr y decl.value ∨ Code.RefDiscr y k := by
  cases decl; rfl

theorem Code.setsFollow_cases (o : Option FVarId) (cs : Cases .impure)
    : Code.SetsFollow o (.cases cs) ↔ ∀ a ∈ cs.alts, Code.SetsFollow none a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.SetsFollow, Cases.alts, List.mem_toArray]
  induction alts with
  | nil => simp [Alts.SetsFollow]
  | cons a as ih => cases a <;> simp [Alts.SetsFollow, ih, Alt.getCode]

theorem Alts.covered_iff
    : ∀ alts : List (Alt .impure),
      (Alts.CtorsCovered alts ∧ Alts.ReuseCovered alts)
        ↔ ∀ a ∈ alts, Code.CtorsCovered a.getCode ∧ Code.ReuseCovered a.getCode
  | [] => by simp [Alts.CtorsCovered, Alts.ReuseCovered]
  | .ctorAlt _ k _ :: as | .default k :: as => by
    have ih := Alts.covered_iff as
    simp only [Alts.CtorsCovered, Alts.ReuseCovered, List.mem_cons, forall_eq_or_imp, Alt.getCode]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨a, c⟩, ih.1 ⟨b, d⟩⟩
    · rintro ⟨⟨a, c⟩, h⟩; have := ih.2 h; exact ⟨⟨a, this.1⟩, c, this.2⟩
  | .alt _ _ _ h :: _ => nomatch h

theorem Code.covered_cases (cs : Cases .impure)
    : (Code.CtorsCovered (.cases cs) ∧ Code.ReuseCovered (.cases cs))
      ↔ ∀ a ∈ cs.alts, Code.CtorsCovered a.getCode ∧ Code.ReuseCovered a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.CtorsCovered, Code.ReuseCovered, Cases.alts, List.mem_toArray]
  exact Alts.covered_iff alts

theorem Code.stores_cases (y : FVarId) (cs : Cases .impure)
    : Code.Stores y (.cases cs) ↔ ∃ a ∈ cs.alts, Code.Stores y a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.Stores, Cases.alts, List.mem_toArray]
  induction alts with
  | nil => simp [Alts.Stores]
  | cons a as ih => cases a <;> simp [Alts.Stores, ih, Alt.getCode]

theorem Alts.hasRefCtor_iff (alts : List (Alt .impure))
    : Alts.HasRefCtor alts ↔ ∃ info k h, .ctorAlt info k h ∈ alts ∧ info.isRef := by
  induction alts with
  | nil => simp [Alts.HasRefCtor]
  | cons a as ih =>
    cases a <;> simp [Alts.HasRefCtor, ih]
    all_goals grind

theorem Code.refDiscr_cases
    (y : FVarId) (tn : Name) (rt : Expr) (d : FVarId) (alts : Array (Alt .impure))
    : Code.RefDiscr y (.cases ⟨tn, rt, d, alts⟩)
      ↔ (d = y ∧ ∃ info k h, .ctorAlt info k h ∈ alts ∧ info.isRef)
        ∨ ∃ a ∈ alts, Code.RefDiscr y a.getCode := by
  rcases alts with ⟨alts⟩
  simp only [Code.RefDiscr, List.mem_toArray, Alts.hasRefCtor_iff]
  apply or_congr Iff.rfl
  induction alts with
  | nil => simp [Alts.RefDiscr]
  | cons a as ih => cases a <;> simp [Alts.RefDiscr, ih, Alt.getCode]

theorem Code.ctorsCovered_cases (cs : Cases .impure)
    : Code.CtorsCovered (.cases cs) ↔ ∀ a ∈ cs.alts, Code.CtorsCovered a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.CtorsCovered, Cases.alts, List.mem_toArray]
  induction alts with
  | nil => simp [Alts.CtorsCovered]
  | cons a as ih => cases a <;> simp [Alts.CtorsCovered, ih, Alt.getCode]

theorem Code.refDiscr_cases' (y : FVarId) (cs : Cases .impure)
    : Code.RefDiscr y (.cases cs)
      ↔ (cs.discr = y ∧ ∃ info k h, .ctorAlt info k h ∈ cs.alts ∧ info.isRef)
        ∨ ∃ a ∈ cs.alts, Code.RefDiscr y a.getCode := by
  rcases cs with ⟨tn, rt, d, alts⟩
  exact Code.refDiscr_cases y tn rt d alts

end Lean.Compiler.LCNF.Sem
