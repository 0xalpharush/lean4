module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Basic

/-!
Properties of `eraseF` (`eraseProjIncFor`) and `Decls.ERT`:

* `eraseF n p ds` only modifies a suffix of `ds` described by `ESuf`, consisting of scalar/USize
  projections and object projections of `p` followed by their `inc`s, and populates the mask with
  the erased projections at distinct field indices (`eraseF_suf`).
* `Decls.ERT` splits across such a suffix without changing it (`Decls.ERT.split`), preserves the
  absence of pending tokens (`Decls.ERT.none`), and composes over list append (`Decls.ERT.append`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

theorem toList_pop_append_back {ds : Array (CodeDecl .impure)} (h : 0 < ds.size)
    : ds.pop.toList ++ [ds.back!] = ds.toList := by
  have := Array.eq_push_pop_back!_of_size_ne_zero (xs := ds) (Nat.pos_iff_ne_zero.1 h)
  conv => rhs; rw [this]
  simp

theorem pop_back! {ds : Array (CodeDecl .impure)} (h : 2 ≤ ds.size)
    : ds.pop.back! = ds[ds.size - 2]! := by
  simp only [Array.back!, Array.size_pop]
  rw [show ds.size - 1 - 1 = ds.size - 2 by omega]
  rw [getElem!_pos ds.pop (ds.size - 2) (by simp; omega), getElem!_pos ds (ds.size - 2) (by omega)]
  simp

theorem MaskOk.init (nFields : Nat) : MaskOk nFields (Array.replicate nFields none) [] := by
  refine ⟨by simp, fun i z => ?_, by simp⟩
  simp only [List.not_mem_nil, iff_false]
  intro h
  rw [Array.getElem?_replicate] at h
  split at h <;> simp at h

theorem MaskOk.set
    {nFields : Nat} {mask : Mask} {zs : List (Nat × FVarId)} (h : MaskOk nFields mask zs)
    {i : Nat} (hi : mask[i]? = some none) (z : FVarId)
    : MaskOk nFields (mask.set! i (some z)) ((i, z) :: zs) := by
  obtain ⟨hs, hm, hnd⟩ := h
  have hlt : i < mask.size := by grind
  have hni : ∀ z', (i, z') ∉ zs := fun z' hz => by rw [(hm i z').2 hz] at hi; cases hi
  refine ⟨by simp [hs], fun j w => ?_, ?_⟩ <;> grind

theorem eraseGoF_suf (nFields : Nat) (p : FVarId)
    : ∀ (fuel : Nat) (ds keep : Array (CodeDecl .impure)) (mask : Mask)
        (done : List (CodeDecl .impure)) (zs : List (Nat × FVarId)),
      ESuf p done keep.toList.reverse zs → MaskOk nFields mask zs
        → ∃ done' zs',
          ds.toList ++ done = (eraseGoF nFields p ds keep mask fuel).1.toList ++ done'
            ∧ ESuf p done' (eraseGoF nFields p ds keep mask fuel).2.1.toList.reverse zs'
            ∧ MaskOk nFields (eraseGoF nFields p ds keep mask fuel).2.2 zs'
  | 0, ds, keep, mask, done, zs, he, hm => ⟨done, zs, rfl, he, hm⟩
  | fuel + 1, ds, keep, mask, done, zs, he, hm => by
    have recur
        : ∀ (ds' keep' : Array (CodeDecl .impure)) (mask' : Mask) (done₁ : List (CodeDecl .impure))
            (zs₁ : List (Nat × FVarId)),
          ESuf p done₁ keep'.toList.reverse zs₁ → MaskOk nFields mask' zs₁
            → ds'.toList ++ done₁ = ds.toList ++ done
            → ∃ done' zs',
              ds.toList ++ done = (eraseGoF nFields p ds' keep' mask' fuel).1.toList ++ done'
                ∧ ESuf p done' (eraseGoF nFields p ds' keep' mask' fuel).2.1.toList.reverse zs'
                ∧ MaskOk nFields (eraseGoF nFields p ds' keep' mask' fuel).2.2 zs' := by
      intro ds' keep' mask' done₁ zs₁ he' hm' heq
      obtain ⟨a, b, h3, h4, h5⟩ := eraseGoF_suf nFields p fuel ds' keep' mask' done₁ zs₁ he' hm'
      exact ⟨a, b, by rw [← heq, h3], h4, h5⟩
    have push1
        : ∀ X,
          IsSUProj X → ds.pop.toList ++ [X] = ds.toList
            → ∃ done' zs',
              ds.toList ++ done
                  = (eraseGoF nFields p ds.pop (keep.push X) mask fuel).1.toList ++ done'
                ∧ ESuf p done'
                  (eraseGoF nFields p ds.pop (keep.push X) mask fuel).2.1.toList.reverse zs'
                ∧ MaskOk nFields (eraseGoF nFields p ds.pop (keep.push X) mask fuel).2.2
                  zs' := fun X hX h =>
      recur _ _ _ (X :: done) zs (by simpa using ESuf.proj hX he) hm (by rw [← h]; simp)
    have pkeep
        : ∀ (decl : LetDecl .impure) i hh n c pe,
          decl.value = .oproj i p hh
            → ds.pop.pop.toList ++ [.let decl, .inc decl.fvarId n c pe] = ds.toList
            → ∃ done' zs',
              ds.toList ++ done
                  = (eraseGoF nFields p ds.pop.pop
                      ((keep.push (.inc decl.fvarId n c pe)).push (.let decl)) mask fuel).1.toList
                    ++ done'
                ∧ ESuf p done'
                  (eraseGoF nFields p ds.pop.pop
                    ((keep.push (.inc decl.fvarId n c pe)).push (.let decl)) mask
                    fuel).2.1.toList.reverse
                  zs'
                ∧ MaskOk nFields
                  (eraseGoF nFields p ds.pop.pop
                    ((keep.push (.inc decl.fvarId n c pe)).push (.let decl)) mask fuel).2.2
                  zs' := fun decl i hh n c pe hv h =>
      recur _ _ _ (.let decl :: .inc decl.fvarId n c pe :: done) zs
        (by simpa using ESuf.keep (c := c) (pe := pe) (n := n) hv he) hm (by rw [← h]; simp)
    have perase
        : ∀ (decl : LetDecl .impure) i hh n c pe,
          decl.value = .oproj i p hh → mask[i]? = some none
            → ds.pop.pop.toList ++ [.let decl, .inc decl.fvarId n c pe] = ds.toList
            → let keep' :=
                ((if (n == 1) = true then keep else keep.push (.inc decl.fvarId (n - 1) c pe)).push
                  (.let decl))
              ∃ done' zs',
                ds.toList ++ done
                    = (eraseGoF nFields p ds.pop.pop keep' (mask.set! i (some decl.fvarId))
                        fuel).1.toList
                      ++ done'
                  ∧ ESuf p done'
                    (eraseGoF nFields p ds.pop.pop keep' (mask.set! i (some decl.fvarId))
                      fuel).2.1.toList.reverse
                    zs'
                  ∧ MaskOk nFields
                    (eraseGoF nFields p ds.pop.pop keep' (mask.set! i (some decl.fvarId)) fuel).2.2
                    zs' := by
      intro decl i hh n c pe hv hmi h
      refine recur _ _ _ (.let decl :: .inc decl.fvarId n c pe :: done) ((i, decl.fvarId) :: zs) ?_
        (hm.set hmi decl.fvarId) (by rw [← h]; simp)
      have := ESuf.erase (c := c) (pe := pe) (n := n) hv he
      split <;> simpa [*] using this
    rw [eraseGoF]
    split
    · rename_i h2
      have h1 := toList_pop_append_back (ds := ds) (by omega)
      have h2' : ds.pop.pop.toList ++ [ds[ds.size - 2]!] = ds.pop.toList := by
        rw [← pop_back! (by omega)]; exact toList_pop_append_back (by simp; omega)
      have h1' : ds.pop.pop.toList ++ [ds[ds.size - 2]!, ds.back!] = ds.toList := by
        rw [← h1, ← h2']; simp
      generalize ds.back! = d at h1 h1' ⊢
      generalize ds[ds.size - 2]! = d' at h1' ⊢
      dsimp only
      split
      · exact push1 _ (by simp [IsSUProj]) h1
      · exact push1 _ (by simp [IsSUProj]) h1
      · split
        · split
          · exact ⟨done, zs, rfl, he, hm⟩
          · rename_i hwz
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, not_or,
                Decidable.not_not]
              at hwz
            obtain ⟨rfl, rfl⟩ := hwz
            split
            · rename_i hmi
              simp only [Bool.not_true, Bool.false_eq_true, ↓ reduceIte]
              exact perase _ _ _ _ _ _ rfl hmi h1'
            · simp only [Bool.not_false, ↓ reduceIte]
              exact pkeep _ _ _ _ _ _ rfl h1'
        · exact ⟨done, zs, rfl, he, hm⟩
      · exact ⟨done, zs, rfl, he, hm⟩
    · exact ⟨done, zs, rfl, he, hm⟩

/-- `eraseF` splits `ds` into an untouched prefix and an `ESuf` suffix recorded in its mask. -/
theorem eraseF_suf (nFields : Nat) (p : FVarId) (ds : Array (CodeDecl .impure))
    : ∃ pre suf suf' zs,
      ds.toList = pre ++ suf ∧ (eraseF nFields p ds).1.toList = pre ++ suf' ∧ ESuf p suf suf' zs
        ∧ MaskOk nFields (eraseF nFields p ds).2 zs := by
  obtain ⟨done', zs', h3, h4, h5⟩ :=
    eraseGoF_suf nFields p ds.size ds #[] (Array.replicate nFields none) [] []
      (by simpa using ESuf.nil) (MaskOk.init nFields)
  refine ⟨
    (eraseGoF nFields p ds #[] (Array.replicate nFields none) ds.size).1.toList,
    done',
    _,
    zs',
    ?_,
    ?_,
    h4,
    h5
  ⟩
  · simpa using h3
  · simp [eraseF]

theorem ESuf.mem
    {p : FVarId} {suf suf' : List (CodeDecl .impure)} {zs : List (Nat × FVarId)}
    (h : ESuf p suf suf' zs)
    : ∀ d ∈ suf, (∃ decl, d = .let decl) ∨ ∃ z n c pe, d = .inc z n c pe := by
  induction h with
  | nil => simp
  | proj hd _ ih =>
    rename_i d _ _ _
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · cases d' <;> simp_all [IsSUProj]
    · exact ih d' hd'
  | keep _ _ ih | erase _ _ ih =>
    intro d' hd'
    simp only [List.mem_cons] at hd'
    rcases hd' with rfl | rfl | hd'
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, _, _, _, rfl⟩
    · exact ih d' hd'

theorem Decls.ERT.append {L : LetVals}
    : ∀ {T₁ T₂ T₃ : TMap} {a b c d : List (CodeDecl .impure)},
      Decls.ERT L T₁ a b T₂ → Decls.ERT L T₂ c d T₃ → Decls.ERT L T₁ (a ++ c) (b ++ d) T₃
  | _, _, _, _, _, _, _, .nil, h => h
  | _, _, _, _, _, _, _, .jp hb ha, h => .jp hb (Decls.ERT.append ha h)
  | _, _, _, _, _, _, _, .decT ht hn ha, h => .decT ht hn (Decls.ERT.append ha h)
  | _, _, _, _, _, _, _, .same h1 h2 h3 h4 ha, h => .same h1 h2 h3 h4 (Decls.ERT.append ha h)

theorem Decls.ERT.none
    {L : LetVals} {T T' : TMap} {ds ds' : List (CodeDecl .impure)} (h : Decls.ERT L T ds ds' T')
    (x : FVarId)
    : T x = none → T' x = none := by
  induction h <;> grind [TMap.set]

theorem Decls.ERT.eq_of_letInc
    {L : LetVals} {T T' : TMap} {ds ds' : List (CodeDecl .impure)} (h : Decls.ERT L T ds ds' T')
    (hs : ∀ d ∈ ds', (∃ decl, d = .let decl) ∨ ∃ z n c pe, d = .inc z n c pe)
    : ds = ds' ∧ T' = T := by
  induction h <;> grind [List.mem_cons_self, List.mem_cons_of_mem]

theorem Decls.ERT.split
    {L : LetVals} {suf : List (CodeDecl .impure)}
    (hs : ∀ d ∈ suf, (∃ decl, d = .let decl) ∨ ∃ z n c pe, d = .inc z n c pe)
    : ∀ {pre ds₀ : List (CodeDecl .impure)} {T T' : TMap},
      Decls.ERT L T ds₀ (pre ++ suf) T' → ∃ pre₀, ds₀ = pre₀ ++ suf ∧ Decls.ERT L T pre₀ pre T'
  | [], _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := h.eq_of_letInc hs
    exact ⟨[], rfl, .nil⟩
  | d :: pre, _, _, _, h => by
    cases h with
    | jp hb hds =>
      obtain ⟨pre₀, rfl, h'⟩ := Decls.ERT.split hs hds
      exact ⟨_ :: pre₀, rfl, .jp hb h'⟩
    | decT ht hn hds =>
      obtain ⟨pre₀, rfl, h'⟩ := Decls.ERT.split hs hds
      exact ⟨_ :: pre₀, rfl, .decT ht hn h'⟩
    | same h1 h2 h3 h4 hds =>
      obtain ⟨pre₀, rfl, h'⟩ := Decls.ERT.split hs hds
      exact ⟨_ :: pre₀, rfl, .same h1 h2 h3 h4 h'⟩

end Lean.Compiler.LCNF.ERSpec
