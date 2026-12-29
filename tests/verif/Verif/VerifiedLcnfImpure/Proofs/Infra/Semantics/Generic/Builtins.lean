module

public import Verif.VerifiedLcnfImpure.Semantics.Generic.Builtins
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Lemmas
public import Lean.Compiler.ExternAttr
import all Lean.Compiler.LCNF.Basic

/-!
Lemmas about the builtin array accesses (`Semantics/Generic/Builtins.lean`): their derived arguments
and the facts that `BuiltinSigsAgree` gives about their signatures in the store.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem builtins_find?_eq_some {b : Builtin} (hb : b ∈ builtins)
    : builtins.find? (·.name == b.name) = some b := by
  cases h : builtins.find? (·.name == b.name) with
  | none =>
    have := List.find?_eq_none.1 h b hb
    simp at this
  | some b' =>
    have hb' := List.mem_of_find?_eq_some h
    have he : b'.name = b.name := by simpa using List.find?_some h
    rw [Builtin.eq_of_name_eq hb' hb he]

theorem fapDerivedArgs?_builtin {b : Builtin} (hb : b ∈ builtins) (as : Array (Arg .impure))
    : fapDerivedArgs? b.name as = some (b.derived.filterMap fun k => argFVar? as[k]!) := by
  simp only [fapDerivedArgs?, builtins_find?_eq_some hb, Option.map_some]

theorem fapDerivedArgs?_none {f : Name} (h : ¬ DerivableName f) (as : Array (Arg .impure))
    : fapDerivedArgs? f as = none := by
  have hfind : builtins.find? (·.name == f) = none :=
    List.find?_eq_none.2 fun b hb => by simp [beq_iff_eq]; exact fun hf => h ⟨b, hb, hf.symm⟩
  simp only [fapDerivedArgs?, hfind, Option.map_none]

theorem fapDerivedArgs?_isSome {f : Name} (h : DerivableName f) (as : Array (Arg .impure))
    : (fapDerivedArgs? f as).isSome := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [fapDerivedArgs?_builtin hb]
  rfl

/-- The arguments that `explicitRc` records as parents of the result of a builtin `f as`. -/
theorem mem_fapDerivedArgs_builtin {b : Builtin} (hb : b ∈ builtins) {as : Array (Arg .impure)}
    : y ∈ (fapDerivedArgs? b.name as).getD [] ↔ ∃ k ∈ b.derived, as[k]? = some (.fvar y) := by
  rw [fapDerivedArgs?_builtin hb, Option.getD_some, List.mem_filterMap]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [← getElem!_fvar]
  cases as[k]! <;> simp [argFVar?, eq_comm]

theorem mem_fapDerivedArgs {f : Name} {as : Array (Arg .impure)}
    : y ∈ (fapDerivedArgs? f as).getD []
      ↔ ∃ k, (∃ b ∈ builtins, b.name = f ∧ k ∈ b.derived) ∧ as[k]? = some (.fvar y) := by
  by_cases hf : DerivableName f
  · obtain ⟨b, hb, rfl⟩ := hf
    rw [mem_fapDerivedArgs_builtin hb]
    constructor
    · rintro ⟨k, hk, ha⟩
      exact ⟨k, ⟨b, hb, rfl, hk⟩, ha⟩
    · rintro ⟨k, ⟨b', hb', he, hk⟩, ha⟩
      obtain rfl := Builtin.eq_of_name_eq hb' hb he
      exact ⟨k, hk, ha⟩
  · simp only [fapDerivedArgs?_none hf, Option.getD_none, List.not_mem_nil, false_iff]
    rintro ⟨k, ⟨b, hb, rfl, -⟩, -⟩
    exact hf ⟨b, hb, rfl⟩

/-- `LetValue.ReadsFrom` in terms of the derived values that `explicitRc` records. -/
theorem LetValue.readsFrom_iff {v : LetValue .impure} {y : FVarId}
    : LetValue.ReadsFrom v y
      ↔ (∃ ys, LetValue.derivedArgs? v = some ys ∧ y ∈ ys) ∨ (∃ i h, v = .uproj i y h)
        ∨ ∃ n off h, v = .sproj n off y h := by
  have hd : ∀ o : Option (List FVarId), (∃ ys, o = some ys ∧ y ∈ ys) ↔ y ∈ o.getD [] := by
    rintro (_ | _) <;> simp
  cases v <;> simp [LetValue.ReadsFrom, LetValue.derivedArgs?, hd, mem_fapDerivedArgs] <;> grind

theorem BuiltinSigsAgree.borrowedSigsAgree
    {sigs : Std.HashMap Name (Signature .impure)} (h : BuiltinSigsAgree sigs)
    : BorrowedSigsAgree sigs := by
  intro f fB hf
  obtain ⟨b, hb, rfl, rfl⟩ := mem_borrowedVariants.1 hf
  obtain ⟨sig, hs, hty, hps⟩ := h.1 b hb b.name (by simp)
  obtain ⟨sigB, hsB, htyB, hpsB⟩ := h.1 b hb b.borrowed (by simp)
  exact ⟨sig, sigB, hs, hsB, htyB.trans hty.symm, hpsB.trans hps.symm⟩

/--
The parameters of the array accesses at the positions that the results of their borrowing variants
are derived from have object types, so boxing never casts the arguments there.
-/
def DerivedParamsObj (sigs : Std.HashMap Name (Signature .impure)) : Prop :=
  ∀ f fB,
    (f, fB) ∈ borrowedVariants
      → ∀ sig,
        sigs[f]? = some sig
          → ∀ k ∈ (borrowedDerived fB).getD [], ∀ h : k < sig.params.size,
            IsObjTy sig.params[k].type ∧ ¬ IsIgnoredTy sig.params[k].type

theorem BuiltinSigsAgree.derivedParamsObj
    {sigs : Std.HashMap Name (Signature .impure)} (h : BuiltinSigsAgree sigs)
    : DerivedParamsObj sigs := by
  intro f fB hf sig hs k hk hlt
  obtain ⟨b, hb, rfl, rfl⟩ := mem_borrowedVariants.1 hf
  obtain ⟨sig', hs', -, hps⟩ := h.1 b hb b.name (by simp)
  obtain rfl : sig = sig' := Option.some.inj (hs.symm.trans hs')
  rw [borrowedDerived_builtin hb, Option.getD_some] at hk
  have hk'
      : (sig.params.toList.map (fun p => (p.borrow, p.type)))[k]?
        = some (sig.params[k].borrow, sig.params[k].type) := by
    simp [hlt]
  rw [hps] at hk'
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp at hk <;> rcases hk with rfl | rfl <;> simp at hk'
    <;> rw [← hk'.2]
    <;> simp [IsObjTy, IsIgnoredTy, ImpureType.object, ImpureType.tobject, ImpureType.erased,
      ImpureType.void]

/-- `S` holds the signatures of the table for `builtins`. -/
def Sigs.BuiltinsAgree (S : Sigs) : Prop := ∀ b ∈ builtins, ∃ sig, S b.name = some sig ∧ b.SigOk sig

theorem BuiltinSigsAgree.builtinsAgree
    {sigs : Std.HashMap Name (Signature .impure)} (h : BuiltinSigsAgree sigs)
    : Sigs.BuiltinsAgree fun f => sigs[f]? := fun b hb =>
  h.1 b hb b.name (by simp)

theorem Sigs.BuiltinsAgree.getElem?
    {S : Sigs} (h : S.BuiltinsAgree)
    {b : Builtin} (hb : b ∈ builtins)
    {ps : Array (Param .impure)} (hps : S.params b.name = some ps)
    (k : Nat)
    : (ps[k]?).map (fun p => (p.borrow, p.type)) = b.params[k]? := by
  obtain ⟨sig, hs, -, hp⟩ := h b hb
  simp only [Sigs.params, hs, Option.map_some, Option.some.injEq] at hps
  subst hps
  rw [← hp]
  simp

theorem Builtin.params_array {b : Builtin} (hb : b ∈ builtins)
    : b.params[b.array]? = some (true, ImpureType.object) := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> rfl

theorem Builtin.array_mem_derived {b : Builtin} (hb : b ∈ builtins) : b.array ∈ b.derived := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp

end Lean.Compiler.LCNF.Sem
