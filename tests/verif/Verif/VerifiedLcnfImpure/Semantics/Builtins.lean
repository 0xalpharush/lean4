module

public import Verif.VerifiedLcnfImpure.Semantics.Heap.Contracts
import all Lean.Compiler.LCNF.Basic

/-!
TODO
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/--
TODO
-/
structure BuiltinContract where
  name : Name
  impureSpec : Impure.Spec
  heapSpec : Heap.Spec

/--
TODO
-/
def arrayGetNatImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs, .nat idx, .erased] =>
    idx ≤ maxSmallNat ∧ ∃ h : idx < xs.length, Q [] xs[idx]
  | _ => False

/--
TODO
-/
def arrayUgetImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs, .scalar ⟨.usize, idx⟩, .erased] =>
    ∃ h : idx.toNat < xs.length, Q [] xs[idx.toNat]
  | _ => False

/--
TODO
-/
def arrayGetBangImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, defVal, .arr xs, .nat idx] =>
    if h : idx < xs.length ∧ idx ≤ maxSmallNat then
      Q [] xs[idx]
    else
      Q [] defVal
  | _ => False

/--
TODO
-/
def arraySetNatImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs, .nat idx, v, .erased] =>
    idx ≤ maxSmallNat ∧ idx < xs.length ∧ Q [] (.arr (xs.set idx v))
  | _ => False

/--
TODO
-/
def arrayUsetImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs, .scalar ⟨.usize, idx⟩, v, .erased] =>
    idx.toNat < xs.length ∧ Q [] (.arr (xs.set idx.toNat v))
  | _ => False

/--
TODO
-/
def arrayEnsureExclusiveImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs] => Q [] (.arr xs)
  | _ => False

/--
TODO
-/
def Heap.EnsureExclusive (a : Addr) (σ : Heap.State)
    (K : Addr → List Heap.Val → Heap.State → Prop) : Prop :=
  ∃ rc ys, σ.heap a = some ⟨rc, .arr ys⟩ ∧
    (rc = 1 → Heap.Val.ptr a ∉ ys) ∧
    ys.all (·.isObj) ∧
    if rc = 1 then
      K a ys σ
    else
      ∃ σ₁ σ₂,
        σ.incAll? ys = some σ₁ ∧
        DecRef σ₁ a σ₂ ∧
        ∀ a', σ₂.heap a' = none →
          K a' ys (σ₂.set a' ⟨1, .arr ys⟩)

/--
TODO
-/
def Heap.SetExclusiveNoDec (a : Addr) (idx : Nat) (v : Heap.Val) (σ : Heap.State)
    (Q : Heap.Post) : Prop :=
  v.isObj = true ∧
  ∃ ys, σ.heap a = some ⟨1, .arr ys⟩ ∧ idx < ys.length ∧
    Q [] (.ptr a) (σ.set a ⟨1, .arr (ys.set idx v)⟩)

/--
TODO
-/
def Heap.ArraySet (a : Addr) (idx : Nat) (v : Heap.Val) (σ : Heap.State)
    (Q : Heap.Post) : Prop :=
  v.isObj = true ∧
  Heap.EnsureExclusive a σ fun a' ys σ₁ =>
    ∃ old, ys[idx]? = some old ∧
      let σ₂ := σ₁.set a' ⟨1, .arr (ys.set idx v)⟩
      ∃ σ₃, DecAll σ₂ [old] σ₃ ∧ Q [] (.ptr a') σ₃

/--
TODO
-/
def arrayGetNatHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .box idx, .erased] =>
    ∃ rc ys v σ₁, σ.heap a = some ⟨rc, .arr ys⟩ ∧ (rc = 1 → Heap.Val.ptr a ∉ ys) ∧
      ys[idx]? = some v ∧ v.isObj = true ∧ σ.inc? v 1 true false = some σ₁ ∧ Q [] v σ₁
  | _ => False

/--
TODO
-/
def arrayGetNatBorrowedHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .box idx, .erased] =>
    ∃ rc ys v, σ.heap a = some ⟨rc, .arr ys⟩ ∧ ys[idx]? = some v ∧ v.isObj = true ∧ Q [] v σ
  | _ => False

/--
TODO
-/
def arrayUgetHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased] =>
    ∃ rc ys v σ₁, σ.heap a = some ⟨rc, .arr ys⟩ ∧ (rc = 1 → Heap.Val.ptr a ∉ ys) ∧
      ys[idx.toNat]? = some v ∧ v.isObj = true ∧ σ.inc? v 1 true false = some σ₁ ∧ Q [] v σ₁
  | _ => False

/--
TODO
-/
def arrayUgetBorrowedHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased] =>
    ∃ rc ys v, σ.heap a = some ⟨rc, .arr ys⟩ ∧ ys[idx.toNat]? = some v ∧ v.isObj = true ∧ Q [] v σ
  | _ => False

/--
TODO
-/
def arrayGetBangHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, defVal, .ptr a, idxVal] =>
    defVal.isObj = true ∧
    ∃ rc ys, σ.heap a = some ⟨rc, .arr ys⟩ ∧
      match idxVal with
      | .box idx =>
        match ys[idx]? with
        | some v => v.isObj = true ∧ ∃ σ₁, σ.inc? v 1 true false = some σ₁ ∧ Q [] v σ₁
        | none => ∃ σ₁, σ.inc? defVal 1 true false = some σ₁ ∧ Q [] defVal σ₁
      | _ => ∃ σ₁, σ.inc? defVal 1 true false = some σ₁ ∧ Q [] defVal σ₁
  | _ => False

/--
TODO
-/
def arrayGetBangBorrowedHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, defVal, .ptr a, idxVal] =>
    defVal.isObj = true ∧
    ∃ rc ys, σ.heap a = some ⟨rc, .arr ys⟩ ∧
      match idxVal with
      | .box idx =>
        match ys[idx]? with
        | some v => v.isObj = true ∧ Q [] v σ
        | none => Q [] defVal σ
      | _ => Q [] defVal σ
  | _ => False

/--
TODO
-/
def arraySetNatHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .box idx, v, .erased] => Heap.ArraySet a idx v σ Q
  | _ => False

/--
TODO
-/
def arrayUsetHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .scalar ⟨.usize, idx⟩, v, .erased] => Heap.ArraySet a idx.toNat v σ Q
  | _ => False

/--
TODO
-/
def arrayEnsureExclusiveHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a] => Heap.EnsureExclusive a σ fun a' _ σ' => Q [] (.ptr a') σ'
  | _ => False

/--
TODO
-/
def arraySetExclusiveNoDecHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .box idx, v, .erased] => Heap.SetExclusiveNoDec a idx v σ Q
  | _ => False

/--
TODO
-/
def arrayUsetExclusiveNoDecHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .scalar ⟨.usize, idx⟩, v, .erased] => Heap.SetExclusiveNoDec a idx.toNat v σ Q
  | _ => False


/--
TODo
-/
def builtinContracts : List BuiltinContract :=
  [{ name := ``Array.getInternal, impureSpec := arrayGetNatImpure, heapSpec := arrayGetNatHeap },
   { name := ``Array.getInternalBorrowed, impureSpec := arrayGetNatImpure, heapSpec := arrayGetNatBorrowedHeap },
   { name := ``Array.get!Internal, impureSpec := arrayGetBangImpure, heapSpec := arrayGetBangHeap },
   { name := ``Array.get!InternalBorrowed, impureSpec := arrayGetBangImpure, heapSpec := arrayGetBangBorrowedHeap },
   { name := ``Array.uget, impureSpec := arrayUgetImpure, heapSpec := arrayUgetHeap },
   { name := ``Array.ugetBorrowed, impureSpec := arrayUgetImpure, heapSpec := arrayUgetBorrowedHeap },
   { name := ``Array.set, impureSpec := arraySetNatImpure, heapSpec := arraySetNatHeap },
   { name := ``Array.uset, impureSpec := arrayUsetImpure, heapSpec := arrayUsetHeap },
   { name := ``Array.ensureExclusive, impureSpec := arrayEnsureExclusiveImpure, heapSpec := arrayEnsureExclusiveHeap },
   { name := ``Array.setExclusiveNoDec, impureSpec := fun _ _ _ => False, heapSpec := arraySetExclusiveNoDecHeap },
   { name := ``Array.usetExclusiveNoDec, impureSpec := fun _ _ _ => False, heapSpec := arrayUsetExclusiveNoDecHeap }]

/--
TODo
-/
def Impure.Env.withBuiltins (Δ : Impure.Env) : Impure.Env := fun f =>
  match builtinContracts.find? (·.name == f) with
  | some b => b.impureSpec
  | none => Δ f

/--
TODo
-/
def Heap.Env.withBuiltins (Δ : Heap.Env) : Heap.Env := fun f =>
  match builtinContracts.find? (·.name == f) with
  | some b => b.heapSpec
  | none => Δ f

end Lean.Compiler.LCNF.Sem
