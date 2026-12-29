module

public import Lean.Compiler.LCNF.Basic
public import Lean.Compiler.ExternAttr
import all Lean.Compiler.LCNF.Basic

/-!
Infrastructure around built-in declarations that are treated specially by the compiler.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/--
For now we specialize the infrastructure around Array accessors and their borrowed equivalent.
We may generalize this framework as we formalize more.
-/
structure Builtin where
  name : Name
  borrowed : Name
  params : List (Bool × Expr)
  ret : Expr
  derived : List Nat
  array : Nat

def builtins : List Builtin :=
  [{ name := ``Array.getInternal, borrowed := ``Array.getInternalBorrowed
     params := [(false, erased), (true, object), (true, tobject), (false, erased)]
     ret := tobject, derived := [1], array := 1 },
   { name := ``Array.get!Internal, borrowed := ``Array.get!InternalBorrowed
     params := [(false, erased), (true, tobject), (true, object), (true, tobject)]
     ret := tobject, derived := [1, 2], array := 2 },
   { name := ``Array.uget, borrowed := ``Array.ugetBorrowed
     params := [(false, erased), (true, object), (false, usize), (false, erased)]
     ret := tobject, derived := [1], array := 1 }]

/--
Signature metadata for an additional compiler-known runtime builtin that does not have a
borrowed/owned pair in `builtins`.
-/
structure ExtraBuiltin where
  name : Name
  params : List (Bool × Expr)
  ret : Expr

def extraBuiltins : List ExtraBuiltin :=
  [{ name := ``Array.set
     params := [(false, erased), (false, object), (true, tobject), (false, tobject), (false, erased)]
     ret := object },
   { name := ``Array.uset
     params := [(false, erased), (false, object), (false, usize), (false, tobject), (false, erased)]
     ret := object },
   { name := ``Array.ensureExclusive
     params := [(false, erased), (false, object)]
     ret := object },
   { name := ``Array.setExclusiveNoDec
     params := [(false, erased), (false, object), (true, tobject), (false, tobject), (false, erased)]
     ret := object },
   { name := ``Array.usetExclusiveNoDec
     params := [(false, erased), (false, object), (false, usize), (false, tobject), (false, erased)]
     ret := object }]

def ExtraBuiltin.SigOk (b : ExtraBuiltin) (sig : Signature .impure) : Prop :=
  sig.type = b.ret ∧ sig.params.toList.map (fun p => (p.borrow, p.type)) = b.params

def builtinNames : List Name :=
  (builtins.flatMap fun b => [b.name, b.borrowed]) ++ extraBuiltins.map (·.name)

/--
`sig` contains the expected signature for `b`.
-/
def Builtin.SigOk (b : Builtin) (sig : Signature .impure) : Prop :=
  sig.type = b.ret ∧ sig.params.toList.map (fun p => (p.borrow, p.type)) = b.params

/--
`sigs` contains the expected signatures for all `builtins` and `extraBuiltins`.
-/
def BuiltinSigsAgree (sigs : Std.HashMap Name (Signature .impure)) : Prop :=
  (∀ b ∈ builtins, ∀ f ∈ [b.name, b.borrowed], ∃ sig, sigs[f]? = some sig ∧ b.SigOk sig) ∧
  (∀ b ∈ extraBuiltins, ∃ sig, sigs[b.name]? = some sig ∧ b.SigOk sig)

/--
All `builtins` and `extraBuiltins` are extern functions.
-/
def BuiltinsExtern (env : Environment) : Prop :=
  ∀ f ∈ builtinNames, isExtern env f = true

theorem array_mem_derived {b : Builtin} (hb : b ∈ builtins) : b.array ∈ b.derived := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp

/-- The builtins have distinct names. -/
theorem Builtin.eq_of_name_eq {b b' : Builtin} (hb : b ∈ builtins) (hb' : b' ∈ builtins)
    (h : b.name = b'.name) : b = b' := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb hb'
  rcases hb with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> simp_all

theorem BuiltinSigsAgree.congr {sigs sigs' : Std.HashMap Name (Signature .impure)}
    (h : BuiltinSigsAgree sigs) (hs : ∀ f ∈ builtinNames, sigs'[f]? = sigs[f]?) :
    BuiltinSigsAgree sigs' := by
  refine ⟨fun b hb f hf => ?_, fun b hb => ?_⟩
  · rw [hs f (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, hf⟩))]
    exact h.1 b hb f hf
  · rw [hs b.name (List.mem_append_right _ (List.mem_map_of_mem hb))]
    exact h.2 b hb

end Lean.Compiler.LCNF.Sem
