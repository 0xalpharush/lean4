module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
import all Lean.Compiler.LCNF.Basic

/-!
The input of `explicitBoxing` satisfies `Decl.ReuseCoveredW` (`BoxingInputOk.reuseCoveredW`): with
`Code.SetsFollow` and pairwise distinct binders, the window of `Code.setsAfterW` after a `reuse`
ends where the one of `Code.setsAfter` ends, since no later set targets the reused object.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

theorem Code.setsAfterW_eq (r : FVarId)
    : ∀ (k : Code .impure) (o : Option FVarId),
      Code.SetsFollow o k → r ∉ Code.binders k
        → Code.setsAfterW r k = if o = some r then Code.setsAfter r k else ([], [])
  | .let decl k, o, hs, hr => by
    have hne : decl.fvarId ≠ r := fun he => hr (he ▸ List.mem_cons_self)
    have ih := Code.setsAfterW_eq r k _ hs (fun h => hr (List.mem_cons_of_mem _ h))
    have hih : Code.setsAfterW r k = ([], []) := by
      rw [ih]; by_cases ha : LetValue.isAlloc decl.value <;> simp [ha, hne]
    simp only [Code.setsAfterW, hih, Code.setsAfter]
    split <;> split <;> rfl
  | .sset x _ _ _ _ k _, o, hs, hr
  | .uset x _ _ k _, o, hs, hr
  | .oset x _ _ k _, o, hs, hr => by
    obtain ⟨rfl, hs'⟩ := hs
    have ih := Code.setsAfterW_eq r k _ hs' hr
    simp only [Code.setsAfterW, Code.setsAfter, Option.some.injEq]
    by_cases hx : x = r
    · subst hx; simp only [↓ reduceIte] at ih ⊢; rw [ih]
    · simp [hx]
  | .inc x _ _ _ k _, o, hs, hr
  | .dec x _ _ _ _ k _, o, hs, hr => by
    have ih := Code.setsAfterW_eq r k none hs hr
    simp only [reduceCtorEq, ↓ reduceIte] at ih
    simp only [Code.setsAfterW, Code.setsAfter, ih]
    split <;> split <;> rfl
  | .jp .., _, _, _
  | .cases .., _, _, _
  | .jmp .., _, _, _
  | .return .., _, _, _
  | .unreach .., _, _, _
  | .setTag .., _, _, _
  | .del .., _, _, _
  | .fun .., _, _, _ => by
    simp only [Code.setsAfterW, Code.setsAfter]; split <;> rfl

mutual

theorem Code.reuseCoveredW_of
    : ∀ {c : Code .impure} {o : Option FVarId},
      Code.SetsFollow o c → (Code.binders c).Nodup → Code.ReuseCovered c → Code.ReuseCoveredW c
  | .let decl k, o, hs, hn, hc => by
    rw [Code.setsFollow_let] at hs
    rw [Code.reuseCovered_let] at hc
    rw [Code.binders, List.nodup_cons] at hn
    refine ⟨?_, Code.reuseCoveredW_of hs hn.2 hc.2⟩
    have h0 := hc.1
    revert h0 hs
    generalize decl.value = v
    cases v <;> intro hs h0 <;> try trivial
    simp only [LetValue.isAlloc, ↓ reduceIte] at hs
    have he := Code.setsAfterW_eq decl.fvarId k _ hs hn.1
    simp only [↓ reduceIte] at he
    unfold ObjSetsCover at h0
    unfold ObjSetsCoverW
    rw [he]
    exact h0
  | .jp ⟨_, _, _, _, b⟩ k, _, hs, hn, hc => by
    simp only [Code.binders] at hn
    have hn' := (List.nodup_cons.1 hn).2
    have hk := (List.nodup_append.1 hn').2.1
    have hb := (List.nodup_append.1 (List.nodup_append.1 hn').1).2.1
    exact ⟨Code.reuseCoveredW_of hs.1 hb hc.1, Code.reuseCoveredW_of hs.2 hk hc.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, hs, hn, hc =>
    Alts.reuseCoveredW_of (alts := alts) hs hn hc
  | .oset _ _ _ k _, _, hs, hn, hc
  | .uset _ _ _ k _, _, hs, hn, hc
  | .sset _ _ _ _ _ k _, _, hs, hn, hc =>
    Code.reuseCoveredW_of (c := k) hs.2 hn hc
  | .setTag _ _ k _, _, hs, hn, hc
  | .inc _ _ _ _ k _, _, hs, hn, hc
  | .dec _ _ _ _ _ k _, _, hs, hn, hc
  | .del _ k _, _, hs, hn, hc =>
    Code.reuseCoveredW_of (c := k) hs hn hc
  | .jmp .., _, _, _, _
  | .return .., _, _, _, _
  | .unreach .., _, _, _, _
  | .fun .., _, _, _, _ =>
    trivial

theorem Alts.reuseCoveredW_of
    : ∀ {alts : List (Alt .impure)},
      Alts.SetsFollow alts → (Alts.binders alts).Nodup → Alts.ReuseCovered alts
        → Alts.ReuseCoveredW alts
  | [], _, _, _ => trivial
  | .ctorAlt _ k _ :: alts, hs, hn, hc
  | .default k :: alts, hs, hn, hc
  | .alt _ _ k _ :: alts, hs, hn, hc => by
    simp only [Alts.binders, List.nodup_append] at hn
    exact ⟨Code.reuseCoveredW_of hs.1 hn.1 hc.1, Alts.reuseCoveredW_of hs.2 hn.2.1 hc.2⟩

end

theorem Decl.reuseCoveredW_of
    {decl : Decl .impure}
    (hwf : Decl.WF decl) (hs : Decl.SetsFollow decl) (hc : Decl.ReuseCovered decl)
    : Decl.ReuseCoveredW decl := by
  have hu := hwf.uniqueBinders
  unfold Decl.UniqueBinders Decl.SetsFollow Decl.ReuseCovered Decl.ReuseCoveredW at *
  rcases hv : decl.value with c | e <;> simp only [hv] at hu hs hc ⊢
  exact Code.reuseCoveredW_of hs (List.nodup_append.1 hu).2.1 hc

/--
The `reuse`s of the input of `explicitBoxing` are covered by their sets (`Decl.ReuseCoveredW`).
-/
theorem BoxingInputOk.reuseCoveredW
    {decls : Array (Decl .impure)} {s : CompilerM.State} (h : BoxingInputOk decls s)
    : ∀ d ∈ decls, Decl.ReuseCoveredW d := fun d hd =>
  Decl.reuseCoveredW_of (h.wf.decls d hd) (h.setsFollow d hd) (h.covered d hd).2

end Lean.Compiler.LCNF.Sem
