module

public import Verif.VerifiedLcnfImpure.Semantics.EndToEnd
import all Lean.Compiler.LCNF.Basic

/-!
The assumption on the input of the impure passes: the output of `toImpure`, the state of the
compiler after it, and the context of the passes.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ExplicitBoxingSpec

/--
The assumption on the state `s` of the compiler after `toImpure` and on the context `ctx` of the
impure passes that does not mention the declarations.
-/
structure ToImpureStateOk (s : CompilerM.State) (ctx : CompilerM.Context) : Prop where
  phase : ctx.phase = .impure
  borrowedNames
    : ∀ f fB, (f, fB) ∈ borrowedVariants → ∀ sig, s.impureSigs[fB]? = some sig → sig.name = fB
  cacheNames : ∀ e ∈ s.auxDeclCache, ¬ IsBoxedName e.2
  cacheSound : AuxCacheSound s.impureSigs s.auxDeclCache
  -- TODO
  lctxTypes : LCtx.ImpureTypesKnown s.lctx
  /--
  All types used in the signatures are proper LCNF impure types.
  -/
  sigImpureTypesKnown : SigImpureTypesKnown s.impureSigs
  /--
  The signatures of relevant built-ins look like they should.
  -/
  builtinSigs : BuiltinSigsAgree s.impureSigs
  /--
  All runtime built-ins are extern.
  TODO: pull out into a joined built-in construct
  -/
  builtinsExtern : BuiltinsExtern s.env

/--
The assumption on the output `decls` of `toImpure` and the state `s` of the compiler after it that
mentions the declarations.
-/
structure ToImpureDeclsOk (decls : Array (Decl .impure)) (s : CompilerM.State) : Prop where
  /--
  The declarations must be syntactically well-formed, e.g. not bind variables twice.
  -/
  wf : Decls.WF decls
  /--
  The declarations are typed: the representation-level conditions that the impure passes rely on
  hold.
  -/
  typed : ∀ decl ∈ decls, Decl.ImpureTyped s.sigs decl
  /--
  The declarations do not make use of any names reserved for later use.
  -/
  names : BoxingNamesFree decls
  -- TODO
  vars : (decls.toList.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys
  -- TODO
  lctx : ∀ decl ∈ decls, Decl.InLCtx s.lctx decl
  -- TODO
  lctxLets : ∀ x d, (s.lctx.letDecls .impure)[x]? = some d → ∃ decl ∈ decls, x ∈ Decl.vars decl
  /--
  The variable name generator will not generate names conflicting with already existing ones.
  -/
  ngen : ∀ decl ∈ decls, NGenFresh s.ngen decl
  sigsKnown
    : ∀ decl ∈ decls, ∀ c, decl.value = .code c → ∀ f, Code.Refs c f → (s.impureSigs[f]?).isSome
  /--
  All declarations have a registered signature.
  -/
  saved : ∀ decl ∈ decls, s.impureSigs[decl.name]? = some decl.toSignature
  /--
  We are not redefining any builtins.
  TODO: merge with `names`
  -/
  builtinNames : ∀ decl ∈ decls, decl.name ∉ builtinNames
  /--
  The declarations do not call the borrowing variants of `builtins`, which the impure passes
  introduce.
  -/
  noBorrowedCalls : ∀ decl ∈ decls, Decl.NoBorrowedCalls decl
  /--
  No variable that is applied as a closure is also projected from, which `explicitRc` mishandles.
  -/
  noProjectedClosure : ∀ decl ∈ decls, ∀ c, decl.value = .code c → Code.NoProjectedClosure c
  -- TODO
  casesTy : ∃ tyOf, ∀ decl ∈ decls, Decl.CasesTyOf tyOf decl
  -- TODO
  ctorsCovered : ∀ decl ∈ decls, Decl.CtorsCovered decl
  -- TODO
  refDiscrsUnstored : ∀ decl ∈ decls, Decl.RefDiscrsUnstored decl
  /-- Imported declarations that need boxed versions have them. -/
  imported
    : ∀ f sig,
      NeedsBoxed s.env s.sigs f → s.impureSigs[f]? = some sig → (∀ d ∈ decls, d.name ≠ f)
        → ∃ sig', s.impureSigs[mkBoxedName f]? = some sig' ∧ sig'.IsBoxedOf sig
  unsaved : BoxingNamesUnsaved decls s.impureSigs
  cacheFresh
    : ∀ d ∈ decls, ∀ i, ∀ e ∈ s.auxDeclCache, e.2 ≠ d.name ++ (`_boxed_const).appendIndexAfter i

/--
The assumption on the input of the impure passes: the output `decls` of `toImpure`, the state `s`
of the compiler after it, and the context `ctx` of the passes.
-/
structure ToImpureOk (decls : Array (Decl .impure)) (s : CompilerM.State) (ctx : CompilerM.Context)
    : Prop extends ToImpureStateOk s ctx, ToImpureDeclsOk decls s

end Lean.Compiler.LCNF.Sem
