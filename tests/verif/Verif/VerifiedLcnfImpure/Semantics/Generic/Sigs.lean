module

public import Verif.VerifiedLcnfImpure.Semantics.Generic.Scalar
public import Verif.VerifiedLcnfImpure.Semantics.Generic.Builtins
public import Verif.VerifiedLcnfImpure.Base.CompilerM
public import Lean.Compiler.LCNF.Types
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
Basic infrastructure around signature stores provided to the semantics.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/--
The signature of each callable function. For functions that do not exist this is `none`.
-/
abbrev Sigs := Name → Option (Signature .impure)

/--
The parameters of `f`.
-/
def Sigs.params (sigs : Sigs) (f : Name) : Option (Array (Param .impure)) :=
  (sigs f).map (·.params)

/--
The result type of `f`.
-/
def Sigs.ret (sigs : Sigs) (f : Name) : Option Expr :=
  (sigs f).map (·.type)

/-- The signatures of the impure declaration store of `s`. -/
abbrev _root_.Lean.Compiler.LCNF.CompilerM.State.sigs (s : CompilerM.State) : Sigs :=
  fun f => s.impureSigs[f]?

theorem _root_.Lean.Compiler.LCNF.CompilerM.State.sigs_eq {s s' : CompilerM.State}
    (h : s'.impureSigs = s.impureSigs) : s'.sigs = s.sigs :=
  congrArg (fun m : Std.HashMap Name (Signature .impure) => fun f => m[f]?) h

def IsIgnoredTy (ty : Expr) : Prop :=
  ty = ImpureType.erased ∨ ty = ImpureType.void

/--
Whether values of type `ty` are `lean_object *`s, as opposed to unboxed scalars.
-/
def IsObjTy (ty : Expr) : Prop :=
  ty = object ∨ ty = tobject ∨ ty = tagged ∨ ty = erased ∨ ty = void

def _root_.Lean.Compiler.LCNF.LitValue.scalarTy? : LitValue → Option ScalarTy
  | .uint8 _ => some .uint8
  | .uint16 _ => some .uint16
  | .uint32 _ => some .uint32
  | .uint64 _ => some .uint64
  | .usize _ => some .usize
  | .float _ => some .float
  | .float32 _ => some .float32
  | _ => none

theorem tobject_isPossibleRef : ImpureType.tobject.isPossibleRef = true := by
  simp [Lean.Expr.isPossibleRef, ImpureType.tobject]


/--
The argument positions that the result of a function is derived from, for functions that return
a part of an argument without incrementing it.
-/
def borrowedDerived (f : Name) : Option (List Nat) :=
  (builtins.find? (·.borrowed == f)).map (·.derived)

/--
`f` takes objects and returns an object. This is required for `f` to be used as part of a closure
in the later passes.
-/
def Sigs.ObjConv (sigs : Sigs) (f : Name) : Prop :=
  (∃ ps, sigs.params f = some ps ∧ ∀ p ∈ ps.toList, IsObjTy p.type) ∧
    ∃ rt, sigs.ret f = some rt ∧ IsObjTy rt

/-- The functions that `explicitRc` may replace by their borrowing variants. -/
def borrowedVariants : List (Name × Name) :=
  builtins.map fun b => (b.name, b.borrowed)

theorem mem_borrowedVariants {f fB : Name}
    : (f, fB) ∈ borrowedVariants ↔ ∃ b ∈ builtins, b.name = f ∧ b.borrowed = fB := by
  simp [borrowedVariants]

theorem borrowedDerived_builtin {b : Builtin} (hb : b ∈ builtins)
    : borrowedDerived b.borrowed = some b.derived := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp [borrowedDerived, builtins]

theorem borrowedDerived_none {n : Name} (h : ∀ f fB, (f, fB) ∈ borrowedVariants → n ≠ fB)
    : borrowedDerived n = none := by
  simp only [borrowedDerived, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  exact fun b hb he => h _ _ (mem_borrowedVariants.2 ⟨b, hb, rfl, rfl⟩) he.symm

theorem borrowed_mem_builtinNames {f fB : Name} (h : (f, fB) ∈ borrowedVariants)
    : fB ∈ builtinNames := by
  obtain ⟨b, hb, -, rfl⟩ := mem_borrowedVariants.1 h
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, by simp⟩)

end Lean.Compiler.LCNF.Sem
