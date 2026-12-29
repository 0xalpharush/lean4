module

public import Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
public import Verif.VerifiedLcnfImpure.Passes.ExplicitRC
public import Verif.VerifiedLcnfImpure.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Semantics.Heap.Contracts
public import Verif.VerifiedLcnfImpure.Semantics.Builtins
public import Lean.Runtime
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing

/-!
The vocabulary of the end-to-end theorem (`impurePipeline_correct`) beyond the semantics, the
passes (`Semantics/Pipeline.lean`), the builtin contracts (`Semantics/Builtins.lean`), and the
transport of contracts (`Semantics/Heap/Contracts.lean`): the contracts after `explicitBoxing`
(`boxingContracts`), the assumptions on the contracts (`ModuleAssumptions`), and the choice of the
constants (`ConstsOk`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType
open Impure

/-! ## Assumptions on the state before the impure passes -/

/--
Every entry `d ↦ a` of the auxiliary declaration cache names a declaration that is not a builtin
array access and whose signature has as many parameters as `d` and the scalar type and the erasure
of the result of `d`.
-/
def AuxCacheSound (sigs : Std.HashMap Name (Signature .impure))
    (cache : List (AuxDeclCacheKey × Name)) : Prop :=
  ∀ (d : Decl .impure) (a : Name), (⟨.impure, d⟩, a) ∈ cache →
    (∀ f fB, (f, fB) ∈ borrowedVariants → a ≠ f ∧ a ≠ fB) ∧
    ∃ sig, sigs[a]? = some sig ∧ sig.params.size = d.params.size ∧
      ScalarTy.ofExpr? sig.type = ScalarTy.ofExpr? d.type ∧
      (IsIgnoredTy sig.type → IsIgnoredTy d.type)

/-- The store has no signatures of the declarations that the pass creates for `decls`. -/
def BoxingNamesUnsaved (decls : Array (Decl .impure)) (sigs : Std.HashMap Name (Signature .impure))
    : Prop :=
  ∀ decl ∈ decls,
    sigs[mkBoxedName decl.name]? = none
      ∧ ∀ i, sigs[decl.name ++ (`_boxed_const).appendIndexAfter i]? = none

end Lean.Compiler.LCNF.Sem

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType
open Sem.Impure

/-! ## Boxed versions -/

/-- `sig'` is the signature of a boxed version of a declaration with signature `sig`. -/
structure _root_.Lean.Compiler.LCNF.Signature.IsBoxedOf (sig' sig : Signature .impure) : Prop where
  type : sig'.type = sig.type.boxed
  size : sig'.params.size = sig.params.size
  params : ∀ (i : Nat) (h : i < sig'.params.size) (h' : i < sig.params.size),
    sig'.params[i].type = sig.params[i].type.boxed ∧ sig'.params[i].borrow = false

/-! ## Assumptions on the contracts -/

/--
The assumptions on the contracts `Δ` of the input under which the output of the pass satisfies them
in their transported form: the contracts are typed, only promise values that have a form after the
pass, and calls without arguments return. The entries of the auxiliary declaration cache name
declarations whose contracts are at least the Impure-level semantics of the cached declarations, and
the constants that auxiliary declarations box are scalars (`ModuleAssumptions.boxedConsts`). The
builtins produce no events, and calls without arguments are constants: they produce no events and do
not depend on the history.
-/
structure ModuleAssumptions (env : Environment) (boxSigs : Sigs)
    (cache : List (AuxDeclCacheKey × Name)) (auxs : List (List (Decl .impure))) (Δ : Env)
    (sigs : Sigs) : Prop where
  typed : TypedContracts sigs Δ
  noBoxedVals : Env.NoBoxedVals env boxSigs Δ
  nullaryTotal : Env.NullaryTotal sigs Δ
  cached : ∀ (d : Decl .impure) a, (⟨.impure, d⟩, a) ∈ cache → ∀ t P,
    Decl.wp sigs Δ d [] t P → Δ a [] t P
  boxedConsts : ∀ c, ((∃ as ∈ auxs, ∃ d ∈ as, Decl.StartsWithNullaryCall d c) ∨
      ∃ d a, (⟨.impure, d⟩, a) ∈ cache ∧ Decl.StartsWithNullaryCall d c) →
    ∀ t P, Δ c [] t P → ∃ s, P [] (.scalar s) ∧ Δ c [] t (fun _ r => r = .scalar s)
  builtinsSilent : ∀ b ∈ builtins, (Δ b.name).Silent
  nullaryConst : ∀ f, (Δ f).nullary.EffectFree

end Lean.Compiler.LCNF.ExplicitBoxingSpec

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec
open Sem.Impure

/-! ## The end-to-end vocabulary -/

/--
The choice of the constants `consts` for the output `d₀` of `toImpure` with the store `s₀` after it
and the auxiliary declarations `auxs` of `explicitBoxing`: the declarations of `d₀` without
parameters and the auxiliary declarations are constants, and every constant is an auxiliary
declaration or has no parameters in the store.
-/
structure ConstsOk (d₀ : Array (Decl .impure)) (s₀ : CompilerM.State)
    (auxs : List (List (Decl .impure))) (consts : Name → Prop) : Prop where
  constsIn : ∀ decl ∈ d₀, Decl.IsConst decl → consts decl.name
  auxConsts : ∀ d ∈ auxs.flatten, consts d.name
  constParams : ∀ c, consts c →
    s₀.sigs.params c = some #[] ∨ ∃ d ∈ auxs.flatten, d.name = c

/--
The contracts after `explicitBoxing` for the source contracts `Δ`, with the names that need boxed
versions in the environment `env` and the store of `s`, where the auxiliary declarations `auxs`
have their semantics for the signatures of the store of `s`.
-/
def boxingContracts (env : Environment) (s : CompilerM.State)
    (auxs : List (List (Decl .impure))) (Δ : Env) : Env :=
  Env.withDecls s.sigs (Env.boxCloTransport env s.sigs Δ) auxs.flatten

end Lean.Compiler.LCNF

end
