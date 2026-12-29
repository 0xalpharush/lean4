module

public import Verif.VerifiedLcnfImpure.Passes.ResetReuse
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BorrowEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
import all Lean.Compiler.LCNF.Basic

/-!
Relational specification of `insertResetReuse`.

The pass makes its decisions with two analyses (`Decl.analyzePropagatedBorrows` and
`Code.isFVarLiveIn`) whose precision is irrelevant for correctness, so the specification only
describes the shape of the change. Up to the borrow annotations of the parameters and join point
parameters (set by `Decl.applyOwnedness`), the output is the input with

* `let w := reset info.size x` inserted somewhere inside an alternative `ctorAlt info` of a
  `cases x`, for a constructor `info` with fields and a fresh variable `w`, and
* `let z := ctor i ys` replaced by `let z := reuse w i u ys` in the scope of such a `w`, where `i`
  has the same layout as `info` and `u` records whether the constructor index changes.

`Code.RR` captures this. Where the pass inserts a `reset` (where `x` is dead) and which allocations
it picks are heuristics that `Code.RR` does not constrain.

The pass takes `w` from the name generator, so its freshness relies on the precondition
`NGenFresh`: the name generator does not produce names that occur in the input, as is the case for
the shared name generator of the compiler. The pass also looks up the join points that the code
reaches through jumps in the local context and throws on a missing one (`BUGS.md`, "Failed join
point lookups"), and it panics on instructions that only later passes introduce (`Decl.PreRC`). The
preconditions are defined in `Semantics/Generic/Invariants.lean`.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

/-! ## The relation -/

/--
The variables that may be reset, each with the constructor that its value was built with: the
discriminants of the enclosing `cases` alternatives.
-/
abbrev Resettable := FVarId → CtorInfo → Prop

/-- The inserted reset tokens in scope, each with the constructor of the cell that it holds. -/
abbrev Tokens := FVarId → CtorInfo → Prop

def Resettable.add (R : Resettable) (x : FVarId) (info : CtorInfo) : Resettable := fun y i =>
  (y = x ∧ i = info) ∨ R y i

def Tokens.add (W : Tokens) (w : FVarId) (info : CtorInfo) : Tokens := fun y i =>
  (y = w ∧ i = info) ∨ W y i

/-- A cell of constructor `info` can hold an object of constructor `i`. -/
def SameLayout (info i : CtorInfo) : Prop :=
  i.size = info.size ∧ i.usize = info.usize ∧ i.ssize = info.ssize

mutual

/--
`Code.RR R W c₁ c₂`: `c₂` is `c₁` with `reset`s of variables in `R` inserted, allocations in the
scope of tokens in `W` (or of inserted tokens) turned into `reuse`s, and borrow annotations of join
point parameters changed.
-/
inductive Code.RR : Resettable → Tokens → Code .impure → Code .impure → Prop
  | reset {R W c₁ c₂} (w : FVarId) (binderName : Name) (x : FVarId) (info : CtorInfo)
    : R x info → info.isRef → Code.RR R (W.add w info) c₁ c₂
      → Code.RR R W c₁ (.let ⟨w, binderName, ImpureType.tobject, .reset info.size x⟩ c₂)
  | let {R W} (decl : LetDecl .impure) {k₁ k₂}
    : Code.RR R W k₁ k₂ → Code.RR R W (.let decl k₁) (.let decl k₂)
  | reuse
    {R W}
    (decl : LetDecl .impure) (w : FVarId) (info i : CtorInfo) (ys : Array (Arg .impure))
    {k₁ k₂}
    : W w info → decl.value = .ctor i ys → SameLayout info i → Code.RR R W k₁ k₂
      → Code.RR R W (.let decl k₁)
        (.let { decl with value := .reuse w i (info.cidx != i.cidx) ys } k₂)
  | jp
    {R W}
    (j : FVarId) (binderName : Name) (ps₁ ps₂ : Array (Param .impure)) (type : Expr)
    {b₁ b₂ k₁ k₂}
    : Params.BorrowEq ps₁ ps₂ → Code.RR R W b₁ b₂ → Code.RR R W k₁ k₂
      → Code.RR R W (.jp ⟨j, binderName, ps₁, type, b₁⟩ k₁) (.jp ⟨j, binderName, ps₂, type, b₂⟩ k₂)
  | cases {R W} (typeName : Name) (resultType : Expr) (discr : FVarId) {alts₁ alts₂}
    : Alts.RR R W discr alts₁ alts₂
      → Code.RR R W (.cases ⟨typeName, resultType, discr, ⟨alts₁⟩⟩)
        (.cases ⟨typeName, resultType, discr, ⟨alts₂⟩⟩)
  | sset {R W} (x : FVarId) (i offset : Nat) (y : FVarId) (ty : Expr) {k₁ k₂}
    : Code.RR R W k₁ k₂ → Code.RR R W (.sset x i offset y ty k₁) (.sset x i offset y ty k₂)
  | uset {R W} (x : FVarId) (i : Nat) (y : FVarId) {k₁ k₂}
    : Code.RR R W k₁ k₂ → Code.RR R W (.uset x i y k₁) (.uset x i y k₂)
  | return {R W} (x : FVarId) : Code.RR R W (.return x) (.return x)
  | jmp {R W} (j : FVarId) (args : Array (Arg .impure)) : Code.RR R W (.jmp j args) (.jmp j args)
  | unreach {R W} (type : Expr) : Code.RR R W (.unreach type) (.unreach type)

/--
`Alts.RR R W discr alts₁ alts₂`: the alternatives of a `cases discr` are related pointwise, and
`discr` may be reset in a constructor alternative.
-/
inductive Alts.RR : Resettable → Tokens → FVarId → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {R W discr} : Alts.RR R W discr [] []
  | ctorAlt {R W discr} (info : CtorInfo) {k₁ k₂ alts₁ alts₂}
    : Code.RR (R.add discr info) W k₁ k₂ → Alts.RR R W discr alts₁ alts₂
      → Alts.RR R W discr (.ctorAlt info k₁ :: alts₁) (.ctorAlt info k₂ :: alts₂)
  | default {R W discr} {k₁ k₂ alts₁ alts₂}
    : Code.RR R W k₁ k₂ → Alts.RR R W discr alts₁ alts₂
      → Alts.RR R W discr (.default k₁ :: alts₁) (.default k₂ :: alts₂)

end

def DeclValue.RR : DeclValue .impure → DeclValue .impure → Prop
  | .code c₁, .code c₂ => Code.RR (fun _ _ => False) (fun _ _ => False) c₁ c₂
  | .extern e₁, .extern e₂ => e₂ = e₁
  | _, _ => False

/--
The relation between an input declaration of `insertResetReuse` and its output: `d₂` is `d₁` with
borrow annotations of the parameters changed and the body transformed according to `Code.RR`, and
the binders of `d₂` are unique, so the inserted variables are fresh.
-/
structure Rel (d₁ d₂ : Decl .impure) : Prop where
  eq : d₂ = { d₁ with params := d₂.params, value := d₂.value }
  params : Params.BorrowEq d₁.params d₂.params
  value : DeclValue.RR d₁.value d₂.value
  fresh : Decl.UniqueBinders d₂

/-! ## Statements -/

/-- The precondition of `Decl.insertResetReuse decl` on the state. -/
def Pre (decl : Decl .impure) (s : CompilerM.State) : Prop := NGenFresh s.ngen decl

/-- A successful run of the pass relates each well-formed input declaration to its output. -/
def PassSpec : Prop :=
  ∀ decls,
    Decls.WF decls → (∀ decl ∈ decls, Decl.PreRC decl)
      → ⦃fun _ s => ∀ decl ∈ decls, Pre decl s⦄
        insertResetReuse.run decls
        ⦃fun r _ _ => AlphaEqv.ListRel Rel decls.toList r.toList; fun _ => True⦄

end Lean.Compiler.LCNF.ResetReuseSpec
