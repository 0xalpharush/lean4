module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Code
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Syn

/-!
`pushProj` keeps `Code.CtorsCovered` and `Decl.RefDiscrsUnstored`, also under the renaming of
internalization.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine

/-! ## Coverage under renaming -/

theorem Code.Renames.setsAfter
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    {x : FVarId} (hs : Code.SetsFollow (some x) c₁)
    : Code.setsAfter (σ x) c₂ = Code.setsAfter x c₁ := by
  induction h using Code.Renames.induction <;> grind [coverage]

theorem Code.Renames.ctors
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    {o : Option FVarId} (hs : Code.SetsFollow o c₁)
    (hc : Code.CtorsCovered c₁)
    : Code.CtorsCovered c₂ := by
  induction h using Code.Renames.induction generalizing o with
  | let_ σ d₁ k₁ d₂ k₂ _ _ _ hv hk ih =>
    rw [Code.setsFollow_let] at hs
    rw [Code.ctorsCovered_let] at hc ⊢
    refine ⟨?_, ih hs hc.2⟩
    have h0 := hc.1
    revert h0 hs
    rw [hv]
    cases d₁.value <;> simp only [LetValue.rename] <;> first | (intro; intro; trivial) | skip
    rename_i info as hh
    intro hs h0
    simp only [LetValue.isAlloc, ↓ reduceIte] at hs
    have := Code.Renames.setsAfter k₁ k₂ _ hk hs
    rw [Ren.set_same] at this
    unfold ObjSetsCover at h0 ⊢
    rw [this]
    exact h0
  | _ =>
    grind [coverage, Code.setsFollow_jp, Code.ctorsCovered_jp, Code.setsFollow_cases,
      Code.ctorsCovered_cases]

/-! ## Origins of variables -/

theorem listRel_append_split {α β : Type} {R : α → β → Prop}
    : ∀ {a₁ b₁ : List α} {a₂ b₂ : List β},
      a₁.length = a₂.length → AlphaEqv.ListRel R (a₁ ++ b₁) (a₂ ++ b₂)
        → AlphaEqv.ListRel R a₁ a₂ ∧ AlphaEqv.ListRel R b₁ b₂
  | [], _, [], _, _, h => ⟨trivial, h⟩
  | _ :: _, _, _ :: _, _, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have := listRel_append_split hl h.2
    exact ⟨⟨h.1, this.1⟩, this.2⟩
  | [], _, _ :: _, _, hl, _
  | _ :: _, _, [], _, hl, _ => by
    simp at hl

theorem altsRel_binders_length {R : Option CtorInfo → Code .impure → Code .impure → Prop}
    : ∀ {l₁ l₂ : List (Alt .impure)},
      (∀ a ∈ l₁, ∀ b : Alt .impure,
          R (Alt.info? a) a.getCode b.getCode
            → (Code.binders a.getCode).length = (Code.binders b.getCode).length)
        → AltsRel R l₁ l₂
        → (Alts.binders l₁).length = (Alts.binders l₂).length
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hf, h => by
    rw [Alts.binders_cons, Alts.binders_cons, List.length_append, List.length_append,
      hf a List.mem_cons_self b (AltRel.getCode h.1),
      altsRel_binders_length (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) h.2]
  | [], _ :: _, _, h
  | _ :: _, [], _, h =>
    nomatch h

theorem Code.Renames.binders_length (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    : (Code.binders c₁).length = (Code.binders c₂).length := by
  induction h using Code.Renames.induction <;> grind [Code.binders, Code.binders_jp,
    Params.Renames.length_eq, Code.binders_cases, altsRel_binders_length]

theorem setParams_origin (O : FVarId → FVarId) (σ : Ren)
    : ∀ {ps₁ ps₂ : List (Param .impure)},
      AlphaEqv.ListRel (fun x₁ x₂ => O x₂ = x₁) (ps₁.map (·.fvarId)) (ps₂.map (·.fvarId))
        → ∀ {y : FVarId}, y ∈ ps₁.map (·.fvarId) → O (σ.setParams ps₁ ps₂ y) = y
  | p₁ :: ps₁, p₂ :: ps₂, h, y, hy => by
    simp only [Ren.setParams]
    by_cases hm : y ∈ ps₁.map (·.fvarId)
    · exact setParams_origin O _ h.2 hm
    · grind [Ren.set_same, Ren.setParams_of_not_mem]
  | [], _, _, _, hy => by simp at hy
  | _ :: _, [], h, _, _ => h.elim

theorem altsRel_binders_split
    {R : Option CtorInfo → Code .impure → Code .impure → Prop} {P : FVarId → FVarId → Prop}
    : ∀ {l₁ l₂ : List (Alt .impure)},
      (∀ a ∈ l₁, ∀ b : Alt .impure,
          R (Alt.info? a) a.getCode b.getCode
            → (Code.binders a.getCode).length = (Code.binders b.getCode).length)
        → AltsRel R l₁ l₂ → AlphaEqv.ListRel P (Alts.binders l₁) (Alts.binders l₂)
        → ∀ b ∈ l₂, ∃ a ∈ l₁,
          R (Alt.info? a) a.getCode b.getCode
            ∧ AlphaEqv.ListRel P (Code.binders a.getCode) (Code.binders b.getCode)
  | [], [], _, _, _, _, hb => by simp at hb
  | a :: as, b :: bs, hf, h, hP, b', hb' => by
    rw [Alts.binders_cons, Alts.binders_cons] at hP
    have hl := hf a List.mem_cons_self b (AltRel.getCode h.1)
    obtain ⟨h₁, h₂⟩ := listRel_append_split hl hP
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact ⟨a, List.mem_cons_self, AltRel.getCode h.1, h₁⟩
    · obtain ⟨a', ha', hr, hp⟩ :=
        altsRel_binders_split (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) h.2 h₂ b' hb'
      exact ⟨a', List.mem_cons_of_mem _ ha', hr, hp⟩
  | [], _ :: _, _, h, _, _, _
  | _ :: _, [], _, h, _, _, _ =>
    nomatch h

/--
Under a renaming whose inverse `O` maps the binders of `c₂` back to those of `c₁` and the renamed
free variables of `c₁` back, the stored variables and discriminants of `c₂` come from those of `c₁`.
-/
theorem Code.Renames.origin
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    (O : FVarId → FVarId) (hO : ∀ y, Code.fv c₁ y → O (σ y) = y)
    (hP : AlphaEqv.ListRel (fun x₁ x₂ => O x₂ = x₁) (Code.binders c₁) (Code.binders c₂))
    : (∀ w, Code.Stores w c₂ → Code.Stores (O w) c₁)
      ∧ (∀ w, Code.RefDiscr w c₂ → Code.RefDiscr (O w) c₁) := by
  induction h using Code.Renames.induction with
  | let_ σ d₁ k₁ d₂ k₂ _ _ _ _ _ ih =>
    simp only [Code.binders] at hP
    have ih :=
      ih
        (fun y hy => by
          by_cases he : y = d₁.fvarId
          · rw [he, Ren.set_same]; exact hP.1
          · rw [Ren.set_ne _ _ he]; exact hO y (.inr ⟨he, hy⟩))
        hP.2
    exact ⟨fun w hw => ih.1 w hw, fun w hw => ih.2 w hw⟩
  | jp σ decl₁ k₁ decl₂ k₂ _ _ _ hps hb _ ihb ihk =>
    have hlb := Code.Renames.binders_length _ _ _ hb
    have hlp := Params.Renames.length_eq hps
    rw [Code.binders_jp, Code.binders_jp] at hP
    have hl
        : (decl₁.params.toList.map (·.fvarId) ++ Code.binders decl₁.value).length
          = (decl₂.params.toList.map (·.fvarId) ++ Code.binders decl₂.value).length := by
      simp only [List.length_append, List.length_map, hlb, hlp]
    obtain ⟨hPB, hK⟩ := listRel_append_split hl hP.2
    obtain ⟨hPP, hB⟩ := listRel_append_split (by simp [hlp]) hPB
    have ihb :=
      ihb
        (fun y hy => by
          by_cases hm : y ∈ decl₁.params.toList.map (·.fvarId)
          · exact setParams_origin O σ hPP hm
          · rw [Ren.setParams_of_not_mem _ hm]; exact hO y ((Code.fv_jp _ _ _).2 (.inl ⟨hm, hy⟩)))
        hB
    have ihk :=
      ihk
        (fun y hy => by
          by_cases he : y = decl₁.fvarId
          · rw [he, Ren.set_same]; exact hP.1
          · rw [Ren.set_ne _ _ he]; exact hO y ((Code.fv_jp _ _ _).2 (.inr hy)))
        hK
    simp only [Code.stores_jp, Code.refDiscr_jp]
    exact ⟨fun w hw => hw.imp (ihb.1 w) (ihk.1 w), fun w hw => hw.imp (ihb.2 w) (ihk.2 w)⟩
  | cases σ cs₁ cs₂ _ _ _ hd halts ih =>
    have hsplit :=
      altsRel_binders_split
        (P := fun x₁ x₂ => O x₂ = x₁)
        (fun a _ b hr => Code.Renames.binders_length a.getCode b.getCode σ hr)
        halts (by rwa [Code.binders_cases, Code.binders_cases] at hP)
    have ihs
        : ∀ b ∈ cs₂.alts, ∃ a ∈ cs₁.alts,
          (∀ w, Code.Stores w b.getCode → Code.Stores (O w) a.getCode)
            ∧ (∀ w, Code.RefDiscr w b.getCode → Code.RefDiscr (O w) a.getCode) := by
      intro b hb
      obtain ⟨a, ha, hr, hp⟩ := hsplit b (by simpa using hb)
      have ha' : a ∈ cs₁.alts := by simpa using ha
      exact
        ⟨a, ha', ih a ha' _ hr (fun y hy => hO y ((Code.fv_cases _ _).2 (.inr ⟨a, ha', hy⟩))) hp⟩
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rw [Code.stores_cases] at hw ⊢
      obtain ⟨b, hb, hw⟩ := hw
      obtain ⟨a, ha, h₁, -⟩ := ihs b hb
      exact ⟨a, ha, h₁ w hw⟩
    · rw [Code.refDiscr_cases'] at hw ⊢
      rcases hw with ⟨hdw, info, k', hk', hm, hi⟩ | ⟨b, hb, hw⟩
      · refine .inl ⟨?_, ?_⟩
        · rw [← hdw, hd]; exact (hO _ ((Code.fv_cases _ _).2 (.inl rfl))).symm
        · obtain ⟨k, hk, hm'⟩ := AltsRel.ctor_mem_right halts (by simpa using hm)
          exact ⟨info, k, hk, by simpa using hm', hi⟩
      · obtain ⟨a, ha, -, h₂⟩ := ihs b hb
        exact .inr ⟨a, ha, h₂ w hw⟩
  | sset _ _ _ _ _ _ _ _ _ _ _ _ ih | uset _ _ _ _ _ _ _ _ _ _ ih =>
    have ih := ih (fun y hy' => hO y (.inr (.inr hy'))) hP
    refine ⟨fun w hw => ?_, fun w hw => ih.2 w hw⟩
    rcases hw with rfl | hw
    · exact .inl (hO _ (.inr (.inl rfl))).symm
    · exact .inr (ih.1 w hw)
  | oset _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih (fun y hy' => hO y (.inr (.inr hy'))) hP
  | setTag _ _ _ _ _ _ _ _ _ ih
  | del _ _ _ _ _ _ _ _ ih
  | inc _ _ _ _ _ _ _ _ _ _ _ ih
  | dec _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih (fun y hy' => hO y (.inr hy')) hP
  | _ => exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩

theorem listRel_lookup
    : ∀ {l₁ l₂ : List FVarId},
      l₂.Nodup → l₁.length = l₂.length
        → ∀ (O : FVarId → FVarId),
          (∀ w ∈ l₂, O w = ((l₂.zip l₁).lookup w).getD w)
            → AlphaEqv.ListRel (fun a b => O b = a) l₁ l₂
  | [], [], _, _, _, _ => trivial
  | x₁ :: l₁, x₂ :: l₂, hn, hl, O, hO => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [List.nodup_cons] at hn
    refine ⟨by simp [hO x₂ List.mem_cons_self, List.zip_cons_cons], ?_⟩
    refine listRel_lookup hn.2 hl O fun w hw => ?_
    have hne : w ≠ x₂ := fun he => hn.1 (he ▸ hw)
    have hb : (w == x₂) = false := beq_false_of_ne hne
    simp [hO w (List.mem_cons_of_mem _ hw), List.zip_cons_cons, List.lookup, hb]
  | [], _ :: _, _, hl, _, _
  | _ :: _, [], _, hl, _, _ => by
    simp at hl

/-- `pushProj` keeps `Decl.CtorsCovered` and `Decl.RefDiscrsUnstored`. -/
theorem Rel.cover
    {d d' : Decl .impure}
    (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hr : Rel d d') (hsf : Decl.SetsFollow d)
    : (Decl.CtorsCovered d → Decl.CtorsCovered d')
      ∧ (Decl.RefDiscrsUnstored d → Decl.RefDiscrsUnstored d') := by
  unfold Decl.CtorsCovered Decl.RefDiscrsUnstored
  unfold Decl.SetsFollow at hsf
  rcases hv : d.value with c | e
  · rw [hv] at hsf
    obtain ⟨c', hv', hr'⟩ := hr.code (Decl.value_pushProj_code hv)
    rw [hv']
    simp only
    have href := Code.pushProj_preserves (hwf.hygienic hv) (htc.code hv)
    have hsf₁ := href.follow _ hsf
    refine ⟨fun hc => Code.Renames.ctors _ _ _ hr' hsf₁ (href.ctors _ hsf hc), fun hu w hw hz => ?_⟩
    have hps := hr.params
    have hfresh := hr.fresh
    unfold Decl.UniqueBinders at hfresh
    rw [hv'] at hfresh
    simp only at hfresh
    have hpar : (Decl.pushProj d).params = d.params := rfl
    let l₂ := Decl.paramIds d' ++ Code.binders c'
    let l₁ := Decl.paramIds d ++ Code.binders (Code.pushProj c)
    have hlen : l₁.length = l₂.length := by
      simp only [l₁, l₂, Decl.paramIds, List.length_append, List.length_map,
        Code.Renames.binders_length _ _ _ hr']
      rw [← Params.Renames.length_eq hps]
      rfl
    let O : FVarId → FVarId := fun w => ((l₂.zip l₁).lookup w).getD w
    have hrel := listRel_lookup hfresh hlen O (fun _ _ => rfl)
    have hlp : (Decl.paramIds d).length = (Decl.paramIds d').length := by
      simp only [Decl.paramIds, List.length_map]; rw [← Params.Renames.length_eq hps]; rfl
    obtain ⟨hP₁, hP₂⟩ := listRel_append_split hlp hrel
    have hcl := hwf.closed
    unfold Decl.Closed at hcl
    rw [hv] at hcl
    have :=
      Code.Renames.origin _ _ _ hr' O
        (fun y hy => by
          have hy' := hcl.1 y (href.fv y hy)
          exact setParams_origin O id (by simpa [Decl.paramIds, hpar] using hP₁)
            (by simpa [hpar, Decl.paramIds] using hy'))
        hP₂
    exact hu (O w) (href.stores _ (this.1 w hw)) (href.refDiscr _ (this.2 w hz))
  · rw [hr.extern (Decl.value_pushProj_extern hv)]
    exact ⟨id, id⟩

end Lean.Compiler.LCNF.PushProjSpec
