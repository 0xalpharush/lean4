module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
import all Lean.Compiler.LCNF.Basic

/-!
The `typeName` of a `cases` is a function `tyOf` of the constructors it matches on, as `toImpure`
sets it to the impure type of their inductive. The Impure level claims that the discriminant has this
type, so alpha-equivalent code, which may differ in `typeName`, makes the same claims when it
satisfies `Code.CasesTyOf` and each `cases` has a constructor alternative.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- The `typeName` of `c` is the image under `tyOf` of each constructor it matches on. -/
def Cases.TyOf (tyOf : Name → Name) (c : Cases .impure) : Prop :=
  ∀ info k h, Alt.ctorAlt info k h ∈ c.alts → c.typeName = tyOf info.name

def Cases.HasCtor (c : Cases .impure) : Prop := ∃ info k h, Alt.ctorAlt info k h ∈ c.alts

/-- A `cases` has a constructor alternative. -/
def Head.HasCtor : Head → Prop
  | .cases _ _ _ ctors => ∃ info, some info ∈ ctors
  | _ => True

/-- `Code.CasesTyOf`, where additionally every `cases` has a constructor alternative. -/
abbrev Code.CasesTyOfCtor (tyOf : Name → Name) : Code .impure → Prop :=
  Code.AllH fun i => Head.CasesOk (fun tn info => tn = tyOf info.name) i ∧ Head.HasCtor i

theorem Head.hasCtor_cases (cs : Cases .impure)
    : Head.HasCtor (.cases cs.typeName cs.resultType cs.discr (cs.alts.toList.map Alt.info?))
      ↔ Cases.HasCtor cs := by
  simp only [Head.HasCtor, Cases.HasCtor, List.mem_map, Array.mem_toList_iff, Alt.info?_eq_some]
  exact ⟨
    fun ⟨info, _, hm, k, hh, he⟩ => ⟨info, k, hh, he ▸ hm⟩,
    fun ⟨info, k, hh, hm⟩ => ⟨info, _, hm, k, hh, rfl⟩
  ⟩

theorem Code.casesTyOf_cases {tyOf : Name → Name} (cs : Cases .impure)
    : Code.CasesTyOf tyOf (.cases cs)
      ↔ Cases.TyOf tyOf cs ∧ ∀ a ∈ cs.alts, Code.CasesTyOf tyOf a.getCode := by
  simp only [Code.all_cases, Head.lift_cases, Head.casesOk_cases, Cases.TyOf]

theorem Code.casesTyOfCtor_cases {tyOf : Name → Name} (cs : Cases .impure)
    : Code.CasesTyOfCtor tyOf (.cases cs)
      ↔ (Cases.TyOf tyOf cs ∧ Cases.HasCtor cs)
        ∧ ∀ a ∈ cs.alts, Code.CasesTyOfCtor tyOf a.getCode := by
  simp only [Code.all_cases, Head.lift_cases, Head.casesOk_cases, Head.hasCtor_cases, Cases.TyOf]

/-- At least two alternatives, at most one of them a default, include a constructor alternative. -/
theorem DefaultsAtMostOne.hasCtor
    {alts : List (Alt .impure)} (h : DefaultsAtMostOne alts) (hl : 2 ≤ alts.length)
    : ∃ info k h, Alt.ctorAlt info k h ∈ alts := by
  match alts, h, hl with
  | .ctorAlt info k h :: _, _, _ => exact ⟨info, k, h, List.mem_cons_self⟩
  | .alt _ _ _ h :: _, _, _ => nomatch h
  | .default _ :: a :: alts, h, _ =>
    cases a with
    | ctorAlt info k h' => exact ⟨info, k, h', List.mem_cons_of_mem _ List.mem_cons_self⟩
    | alt _ _ _ h => nomatch h
    | default _ => simp [DefaultsAtMostOne] at h

end Lean.Compiler.LCNF.Sem
