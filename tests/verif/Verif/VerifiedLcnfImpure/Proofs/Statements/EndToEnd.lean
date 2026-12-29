module

public import Verif.VerifiedLcnfImpure.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Semantics.Pipeline

/-!
The impure passes end to end (`impurePipeline`), from the output of `toImpure`: if it satisfies
Impure-level contracts `Δ` extended with the value-level builtin contracts (`Impure.Env.withBuiltins Δ`),
the output of the pipeline satisfies the Heap-level contracts derived (`Heap.ofImpure`) from the
contracts after `explicitBoxing` (`boxingContracts`: `Δ` transported to the closure convention after
the pass, where its auxiliary declarations have their own semantics), extended with the heap-level
builtin contracts (`Heap.Env.withBuiltins`).

The hypotheses are the facts about the input of the passes (`ToImpureOk`: the output of
`toImpure`, the state after it and the context of the passes), the run of the pipeline, the choice
of the constants (`ConstsOk`), and the assumptions on the contracts (`ModuleAssumptions`). The
assumptions on the contracts refer to the state after `toImpure`, except for the names that need
boxed versions (`NeedsBoxed`), which depend on the borrow annotations that `inferBorrow` saves in
the store, and which the final store determines.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec

/--
The impure passes (`impurePipeline`) from the output `d₀` of `toImpure` in the state `s₀` to the
output `d'` in the state `s'`: if `d₀` satisfies `Δb := Impure.Env.withBuiltins Δ`, `d'` satisfies the
Heap-level contracts derived from `boxingContracts` of `Δb` extended with the heap-level builtin
contracts (`Heap.Env.withBuiltins`), for the constants `consts` chosen on `d₀` and the auxiliary
declarations `auxs` of `explicitBoxing` (`ConstsOk`). The auxiliary declarations are declarations of
`d'` named after declarations of `d₀`, and `auxs` holds the versions that `explicitBoxing` saved in
the store.
-/
theorem impurePipeline_correct
    {d₀ d' : Array (Decl .impure)} {s₀ s' : CompilerM.State} {ctx : CompilerM.Context}
    (h₀ : ToImpureOk d₀ s₀ ctx) (hrun : impurePipeline d₀ ctx s₀ = .ok (d', s'))
    : ∃ auxs : List (List (Decl .impure)),
      (∀ a ∈ auxs.flatten,
          s'.impureDecls[a.name]? = some a ∧ (∃ x ∈ d', x.name = a.name)
            ∧ ∃ src ∈ d₀, ∃ i, a.name = src.name ++ (`_boxed_const).appendIndexAfter i)
        ∧ ∀ Δ consts G,
          let Δb := Impure.Env.withBuiltins Δ
          ModuleAssumptions s₀.env s'.sigs s₀.auxDeclCache auxs Δb s₀.sigs
            → ConstsOk d₀ s₀ auxs consts
            → Impure.Env.AdmitsConsts (boxingContracts s₀.env s' auxs Δb) consts G
            → Impure.ModuleOk (s₀.sigs) Δb d₀
            → Heap.ModuleOk s'.sigs
              (Heap.Env.withBuiltins
                (Heap.ofImpure s'.sigs consts G consts (boxingContracts s₀.env s' auxs Δb)))
              d' := by
  sorry

end Lean.Compiler.LCNF
