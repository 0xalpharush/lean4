module

public import Lean.Expr
import all Lean.Expr

/-!
Lawfulness of the derived `BEq` instance of `FVarId`.
-/

@[expose] public section

namespace Lean

instance : LawfulBEq FVarId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg FVarId.mk (eq_of_beq (α := Name) h)
  rfl {a} := by
    cases a
    exact BEq.rfl (α := Name)

instance : DecidableEq FVarId := fun a b => decidable_of_iff (a == b) beq_iff_eq

end Lean
