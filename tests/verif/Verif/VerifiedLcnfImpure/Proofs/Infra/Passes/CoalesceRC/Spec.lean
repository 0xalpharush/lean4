module

public import Verif.VerifiedLcnfImpure.Passes.CoalesceRC
public import Verif.VerifiedLcnfImpure.Base.Lawful
import all Lean.Compiler.LCNF.Basic

/-!
Pure specification of `coalesceRC`. A basic block extends through `let`s, RC and set instructions
and the continuations of join point declarations, and ends at `cases`, `jmp`, `return` and
`unreach`. `Code.coal I D c` processes the rest `c` of a block whose earlier part has `inc`s and
`dec`s summing to `I x` and `D x` for each `x`: an `inc` is replaced by the sum of all `inc`s of its
variable in the block if no earlier `inc` has a positive count and is dropped otherwise, and the
last `dec` of a variable is replaced by the sum of all its `dec`s in the block while the others are
dropped.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.CoalSpec

/-- The sum of the counts of the `inc`s of `x` in the rest of the block. -/
def Code.incsB (x : FVarId) : Code .impure → Nat
  | .inc y n _ _ k _ => (if y = x then n else 0) + Code.incsB x k
  | .let _ k
  | .jp _ k
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _ =>
    Code.incsB x k
  | _ => 0

/-- The sum of the counts of the `dec`s of `x` in the rest of the block. -/
def Code.decsB (x : FVarId) : Code .impure → Nat
  | .dec y n _ _ _ k _ => (if y = x then n else 0) + Code.decsB x k
  | .let _ k
  | .jp _ k
  | .inc _ _ _ _ k _
  | .del _ k _
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _ =>
    Code.decsB x k
  | _ => 0

/-- The rest of the block has a `dec` of `x`. -/
def Code.hasDecB (x : FVarId) : Code .impure → Bool
  | .dec y _ _ _ _ k _ => decide (y = x) || Code.hasDecB x k
  | .let _ k
  | .jp _ k
  | .inc _ _ _ _ k _
  | .del _ k _
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _ =>
    Code.hasDecB x k
  | _ => false

def upd (f : FVarId → Nat) (x : FVarId) (n : Nat) : FVarId → Nat := fun y =>
  if y = x then f x + n else f y

def Code.coal (I D : FVarId → Nat) (code : Code .impure) : Code .impure :=
  match code with
  | .inc x n chk p k h =>
    if I x = 0 then
      .inc x (n + Code.incsB x k) chk p (Code.coal (upd I x n) D k) h
    else
      Code.coal (upd I x n) D k
  | .dec x n chk p o k h =>
    if Code.hasDecB x k then
      Code.coal I (upd D x n) k
    else
      .dec x (D x + n) chk p o (Code.coal I (upd D x n) k) h
  | .let decl k =>
    .let decl (Code.coal I D k)
  | .jp decl k =>
    .jp
      ⟨
        decl.fvarId,
        decl.binderName,
        decl.params,
        decl.type,
        Code.coal (fun _ => 0) (fun _ => 0) decl.value
      ⟩
      (Code.coal I D k)
  | .cases c =>
    .cases (c.updateAlts (c.alts.attach.map fun ⟨alt, _⟩ =>
      alt.updateCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode)))
  | .del x k h => .del x (Code.coal I D k) h
  | .oset x i y k h => .oset x i y (Code.coal I D k) h
  | .uset x i y k h => .uset x i y (Code.coal I D k) h
  | .sset x i o y ty k h => .sset x i o y ty (Code.coal I D k) h
  | .setTag x i k h => .setTag x i (Code.coal I D k) h
  | .return .. | .jmp .. | .unreach .. | .fun .. => code
termination_by sizeOf code

def Decl.coal (decl : Decl .impure) : Decl .impure := {
  decl with
  value := decl.value.mapCode (Code.coal (fun _ => 0) (fun _ => 0))
}

end Lean.Compiler.LCNF.CoalSpec
