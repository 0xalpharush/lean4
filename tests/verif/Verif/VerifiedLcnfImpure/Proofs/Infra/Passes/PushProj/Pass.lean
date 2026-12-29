module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Attach
public import Verif.VerifiedLcnfImpure.Base.Axioms
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.InternalizeProof
import all Lean.Compiler.LCNF.Basic

/-!
The monadic `pushProj` pass of `Passes/PushProj.lean` computes the pure projection pushing of
`Proofs/Infra/Passes/PushProj/Spec.lean` (the fuel always suffices), and then internalizes the
result, which yields an output related to the input by `Rel` whenever the pure result satisfies
`InternalizeSpec.Decl.Safe` (`Proofs/Infra/Util/InternalizeProof.lean`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.PushProjSpec

/-- The alternatives `orig` with `pushed[i]` attached to alternative `i`. -/
def attachAlts (orig : Array (Alt .impure)) (pushed : Array (Array (CodeDecl .impure)))
    : Array (Alt .impure) :=
  orig.mapIdx fun i a => Ref.Alt.updateCode a (attachCodeDecls pushed[i]! a.getCode)

theorem Ref.Alt.getCode_updateCode (a : Alt pu) (k : Code pu)
    : (Ref.Alt.updateCode a k).getCode = k := by
  cases a <;> rfl

theorem Ref.Alt.updateCode_updateCode (a : Alt pu) (k k' : Code pu)
    : Ref.Alt.updateCode (Ref.Alt.updateCode a k) k' = Ref.Alt.updateCode a k' := by
  cases a <;> rfl

theorem _root_.Array.size_pos_of_isEmpty_false {xs : Array α} (h : xs.isEmpty = false)
    : 0 < xs.size := by
  rcases xs with ⟨l⟩; cases l <;> simp_all

/-- The variable of a projection declaration, which `Cases.pushProjs.go` may push. -/
def projVar? : CodeDecl .impure → Option FVarId
  | .let decl =>
    match decl.value with
    | .uproj .. | .oproj .. | .sproj .. => some decl.fvarId
    | _ => none
  | _ => none

theorem pushProjsGo_eq_step
    {decls : Array (CodeDecl .impure)} (h : decls.isEmpty = false) (pushed altsUsed ctx ctxUsed)
    : pushProjsGo decls pushed altsUsed ctx ctxUsed
      = match projVar? decls.back! with
        | some p =>
          if ctxUsed.contains p = false then
            pushProjsGo decls.pop
              (pushed.mapIdx fun i ds =>
                if altsUsed[i]!.contains p then #[decls.back!] ++ ds else ds)
              (altsUsed.map fun used =>
                if used.contains p then decls.back!.collectUsed used else used)
              ctx ctxUsed
          else
            pushProjsGo decls.pop pushed altsUsed (ctx.push decls.back!)
              (decls.back!.collectUsed ctxUsed)
        | none => (decls.pop.push decls.back! ++ ctx.reverse, pushed) := by
  rw [pushProjsGo]
  simp only [h, Bool.false_eq_true, ↓ reduceIte]
  generalize decls.back! = b
  cases b <;> simp only [projVar?]
  rename_i decl
  cases decl.value <;> simp

theorem pushProjs_go_eq_step
    {decls : Array (CodeDecl .impure)} (h : decls.isEmpty = false) (alts altsUsed ctx ctxUsed)
    : Cases.pushProjs.go decls alts altsUsed ctx ctxUsed
      = match projVar? decls.back! with
        | some p =>
          if ctxUsed.contains p = false then do
            let alts ←
              alts.mapIdxM fun i alt =>
                alt.mapCodeM fun k => do
                  if altsUsed[i]!.contains p then
                    return attachCodeDecls #[decls.back!] k
                  else
                    return k
            Cases.pushProjs.go decls.pop alts
              (altsUsed.map fun used =>
                if used.contains p then decls.back!.collectUsed used else used)
              ctx ctxUsed
          else
            Cases.pushProjs.go decls.pop alts altsUsed (ctx.push decls.back!)
              (decls.back!.collectUsed ctxUsed)
        | none => pure (decls.pop.push decls.back! ++ ctx.reverse, alts) := by
  rw [Cases.pushProjs.go]
  simp only [h, Bool.false_eq_true, ↓ reduceIte]
  generalize decls.back! = b
  cases b <;> simp only [projVar?]
  rename_i decl
  cases decl.value <;> simp

theorem map_ite_pure
    {m : Type → Type} [Monad m] [LawfulMonad m] (f : α → β) (c : Prop) [Decidable c] (a b : α)
    : f <$> (if c then pure a else pure b : m α) = pure (f (if c then a else b)) := by
  split <;> simp

theorem pushProjsGo_size
    : ∀ (n : Nat) (decls : Array (CodeDecl .impure)),
      decls.size = n
        → ∀ pushed altsUsed ctx ctxUsed,
          (pushProjsGo decls pushed altsUsed ctx ctxUsed).2.size = pushed.size := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro decls hn pushed altsUsed ctx ctxUsed
    cases he : decls.isEmpty
    · rw [pushProjsGo_eq_step he]
      have hlt : decls.pop.size < n := by have := Array.size_pos_of_isEmpty_false he; simp; omega
      split
      · split
        · rw [ih _ hlt _ rfl]; simp
        · exact ih _ hlt _ rfl _ _ _ _
      · rfl
    · rw [pushProjsGo]; simp [he]

theorem attachAlts_push
    (orig : Array (Alt .impure)) (pushed : Array (Array (CodeDecl .impure)))
    (hsz : pushed.size = orig.size)
    (b : CodeDecl .impure) (p : FVarIdHashSet → Bool) (altsUsed : Array FVarIdHashSet)
    : (attachAlts orig pushed).mapIdx (fun i alt =>
        Ref.Alt.updateCode alt
          (if p altsUsed[i]! then attachCodeDecls #[b] alt.getCode else alt.getCode))
      = attachAlts orig (pushed.mapIdx fun i ds => if p altsUsed[i]! then #[b] ++ ds else ds) := by
  apply Array.ext
  · simp [attachAlts]
  · intro i h₁ h₂
    have hi : i < orig.size := by simpa [attachAlts] using h₁
    have hp : i < pushed.size := by omega
    simp only [attachAlts, Array.getElem_mapIdx]
    rw [getElem!_pos (pushed.mapIdx _) i (by simpa using hp), getElem!_pos pushed i hp]
    simp only [Array.getElem_mapIdx]
    split
      <;> simp [Ref.Alt.getCode_updateCode, Ref.Alt.updateCode_updateCode, attachCodeDecls_append]

theorem pushProjs_go_eq
    : ∀ (n : Nat) (decls : Array (CodeDecl .impure)),
      decls.size = n
        → ∀ pushed altsUsed ctx ctxUsed (orig : Array (Alt .impure)),
          pushed.size = orig.size
            → Cases.pushProjs.go decls (attachAlts orig pushed) altsUsed ctx ctxUsed
              = pure (
                (pushProjsGo decls pushed altsUsed ctx ctxUsed).1,
                attachAlts orig (pushProjsGo decls pushed altsUsed ctx ctxUsed).2
              ) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro decls hn pushed altsUsed ctx ctxUsed orig hsz
    cases he : decls.isEmpty
    · rw [pushProjsGo_eq_step he, pushProjs_go_eq_step he]
      have hlt : decls.pop.size < n := by have := Array.size_pos_of_isEmpty_false he; simp; omega
      split
      · split
        · simp only [Alt.mapCodeM_eq, Alt.updateCode_eq, bind_pure_comp, map_ite_pure,
            Array.mapIdxM_pure, pure_bind]
          rw [attachAlts_push orig pushed hsz _ (fun u => u.contains _) altsUsed]
          exact ih _ hlt _ rfl _ _ _ _ _ (by simp [hsz])
        · exact ih _ hlt _ rfl _ _ _ _ _ hsz
      · rfl
    · rw [pushProjsGo, Cases.pushProjs.go]; simp [he]

def AllLets (ds : Array (CodeDecl .impure)) : Prop := ∀ d ∈ ds, ∃ decl, d = .let decl

theorem pushProjGo_attach
    (ds : Array (CodeDecl .impure)) (h : AllLets ds)
    (k : Code .impure) (acc : Array (CodeDecl .impure))
    : Code.pushProjGo (attachCodeDecls ds k) acc = Code.pushProjGo k (acc ++ ds) := by
  rcases ds with ⟨l⟩
  simp only [attachCodeDecls_eq_foldr, AllLets, List.mem_toArray] at *
  induction l generalizing acc with
  | nil => simp
  | cons d l ih =>
    obtain ⟨decl, rfl⟩ := h d (by simp)
    simp only [List.foldr_cons, attachCodeDecl]
    rw [Code.pushProjGo, ih _ (fun d hd => h d (by simp [hd]))]
    congr 1
    rcases acc with ⟨a⟩
    simp

theorem pushProj_go_attach
    (ds : Array (CodeDecl .impure)) (h : AllLets ds)
    (k : Code .impure) (acc : Array (CodeDecl .impure)) (fuel : Nat)
    : LCNF.Code.pushProj.go (attachCodeDecls ds k) acc fuel
      = LCNF.Code.pushProj.go k (acc ++ ds) fuel := by
  rcases ds with ⟨l⟩
  simp only [attachCodeDecls_eq_foldr, AllLets, List.mem_toArray] at *
  induction l generalizing acc with
  | nil => simp
  | cons d l ih =>
    obtain ⟨decl, rfl⟩ := h d (by simp)
    simp only [List.foldr_cons, attachCodeDecl]
    rw [LCNF.Code.pushProj.go, ih _ (fun d hd => h d (by simp [hd]))]
    congr 1
    rcases acc with ⟨a⟩
    simp

theorem projVar?_some {b : CodeDecl .impure} {p : FVarId} (h : projVar? b = some p)
    : ∃ decl, b = .let decl ∧ decl.fvarId = p := by
  unfold projVar? at h
  split at h
  · split at h <;> simp_all
  · simp at h

theorem pushProjsGo_allLets
    : ∀ (n : Nat) (decls : Array (CodeDecl .impure)),
      decls.size = n
        → ∀ pushed altsUsed ctx ctxUsed,
          (∀ ds ∈ pushed, AllLets ds)
            → ∀ ds ∈ (pushProjsGo decls pushed altsUsed ctx ctxUsed).2, AllLets ds := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro decls hn pushed altsUsed ctx ctxUsed hp
    cases he : decls.isEmpty
    · rw [pushProjsGo_eq_step he]
      have hlt : decls.pop.size < n := by have := Array.size_pos_of_isEmpty_false he; simp; omega
      split
      · rename_i p hb
        split
        · refine ih _ hlt _ rfl _ _ _ _ ?_
          intro ds hds
          simp only [Array.mem_mapIdx] at hds
          obtain ⟨i, hi, rfl⟩ := hds
          split
          · intro d hd
            simp only [Array.mem_append, List.mem_toArray, List.mem_singleton] at hd
            rcases hd with rfl | hd
            · obtain ⟨decl, h, -⟩ := projVar?_some hb; exact ⟨decl, h⟩
            · exact hp _ (Array.getElem_mem hi) d hd
          · exact hp _ (Array.getElem_mem hi)
        · exact ih _ hlt _ rfl _ _ _ _ hp
      · exact hp
    · rw [pushProjsGo]; simpa [he] using hp

/-! ## Fuel -/

theorem casesDepth_cases (c : Cases pu)
    : (Code.cases c).casesDepth = Alts.casesDepth c.alts.toList + 1 := by
  rcases c with ⟨_, _, _, ⟨alts⟩⟩; rfl

theorem casesDepth_jp (decl : FunDecl pu) (k : Code pu)
    : (Code.jp decl k).casesDepth = max decl.value.casesDepth k.casesDepth := by
  cases decl; rfl

theorem casesDepth_le_of_mem {alts : List (Alt pu)} {a : Alt pu} (h : a ∈ alts)
    : a.getCode.casesDepth ≤ Alts.casesDepth alts := by
  induction alts with
  | nil => simp at h
  | cons b alts ih =>
    rcases List.mem_cons.1 h with rfl | h
    · cases a <;> simp only [Alts.casesDepth, Alt.getCode] <;> exact Nat.le_max_left _ _
    · have := ih h
      cases b <;> simp only [Alts.casesDepth] <;> omega

/-! ## The monadic pass computes the pure functions -/

theorem attachAlts_empty (alts : Array (Alt .impure))
    : attachAlts alts (alts.map fun _ => #[]) = alts := by
  apply Array.ext
  · simp [attachAlts]
  · intro i h₁ h₂
    simp only [attachAlts, Array.getElem_mapIdx]
    rw [getElem!_pos _ i (by simpa using h₂)]
    cases alts[i] <;> simp [Ref.Alt.updateCode, Alt.getCode]

theorem pushProj_go_spec
    : ∀ (c : Code .impure) (decls : Array (CodeDecl .impure)) (fuel : Nat),
      c.casesDepth ≤ fuel
        → ⦃fun _ _ => True⦄
          LCNF.Code.pushProj.go c decls fuel
          ⦃fun r _ _ => r = Code.pushProjGo c decls⦄ := by
  apply Code.pushProjGo.induct
    (motive2 := fun c decls =>
      ∀ fuel,
        (Code.cases c).casesDepth ≤ fuel
          → ⦃fun _ _ => True⦄
            LCNF.Cases.pushProjs c decls fuel
            ⦃fun r _ _ => r = Cases.pushProjs c decls⦄)
  case case2 =>
    intro decls decl k ihv ihk fuel h
    rw [casesDepth_jp] at h
    have hv : ⦃fun _ _ => True⦄
        LCNF.Code.pushProj decl.value fuel
        ⦃fun r _ _ => r = Code.pushProjGo decl.value #[]⦄ := by
      rw [LCNF.Code.pushProj]; exact ihv fuel (by omega)
    have hk := ihk fuel (by omega)
    rw [LCNF.Code.pushProj.go, Code.pushProjGo]
    vcgen with finish
  case case14 =>
    intro c decls altsUsed ctxUsed r ih fuel h
    have hr
        : r
          = pushProjsGo decls (c.alts.map fun _ => #[]) (c.alts.map (·.getCode.collectUsed)) #[]
            (({} : FVarIdHashSet) |>.insert c.discr) := by
      simp only [r, altsUsed, ctxUsed, Array.map_attach_eq_pmap, Array.pmap_eq_map]
    clear_value r
    rw [casesDepth_cases] at h
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hgo :=
      pushProjs_go_eq _ decls rfl (c.alts.map fun _ => #[]) (c.alts.map (·.getCode.collectUsed)) #[]
        (({} : FVarIdHashSet) |>.insert c.discr) c.alts (by simp)
    rw [attachAlts_empty, ← hr] at hgo
    have hall : ∀ ds ∈ r.2, AllLets ds := by
      rw [hr]
      refine pushProjsGo_allLets _ _ rfl _ _ _ _ ?_
      intro ds hds
      simp only [Array.mem_map] at hds
      obtain ⟨_, _, rfl⟩ := hds
      simp [AllLets]
    have hlets : ∀ i : Nat, AllLets r.2[i]! := by
      intro i
      by_cases hi : i < r.2.size
      · rw [getElem!_pos _ i hi]; exact hall _ (Array.getElem_mem hi)
      · rw [getElem!_neg _ i hi]; intro d hd; exact absurd hd (Array.not_mem_empty d)
    have hsz : r.2.size = c.alts.size := by
      rw [hr]; exact (pushProjsGo_size _ decls rfl _ _ _ _).trans (by simp)
    have hm :=
      Array.mapMonoM_spec (attachAlts c.alts r.2)
        (fun x => x.mapCodeM fun x => x.pushProj fuel)
        (fun x => Ref.Alt.updateCode x (Code.pushProj x.getCode))
        (by
          intro x hx
          simp only [attachAlts, Array.mem_mapIdx] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          have :=
            ih i c.alts[i] (Array.getElem_mem hi) fuel (by
              have := casesDepth_le_of_mem (Array.mem_toList_iff.2 (Array.getElem_mem hi)); omega)
          rw [Alt.mapCodeM_eq, Ref.Alt.getCode_updateCode, LCNF.Code.pushProj,
            pushProj_go_attach _ (hlets i)]
          rw [Array.empty_append]
          clear ih hr hgo
          vcgen
          rw [Alt.updateCode_eq, Code.pushProj, pushProjGo_attach _ (hlets i), Array.empty_append])
    rw [LCNF.Cases.pushProjs, Cases.pushProjs]
    simp only []
    rw [hgo, pure_bind, ← hr]
    dsimp only
    vcgen
    subst_vars
    congr 3
    apply Array.ext
    · simp [attachAlts]
    · intro i h₁ h₂
      simp only [attachAlts, Array.getElem_map, Array.getElem_mapIdx, Array.getElem_attach,
        Alt.updateCode_eq, Ref.Alt.getCode_updateCode, Ref.Alt.updateCode_updateCode, Code.pushProj]
      rw [pushProjGo_attach _ (hlets i)]
      simp
  all_goals
    intros
    rw [LCNF.Code.pushProj.go, Code.pushProjGo]
    first | (vcgen; done) | (apply_assumption; simpa [Code.casesDepth] using ‹_ ≤ _›)

theorem pushProj_code_spec (c : Code .impure)
    : ⦃fun _ _ => True⦄ LCNF.Code.pushProj c ⦃fun r _ _ => r = Code.pushProj c⦄ := by
  rw [LCNF.Code.pushProj]
  exact pushProj_go_spec c #[] _ (Nat.le_refl _)

/-! ## Declarations and the pass -/

/--
`Decl.pushProj` relates its input to its output by `Rel`, provided that internalizing the result of
the projection pushing is safe.
-/
theorem pushProj_decl_spec_of_safe
    (decl : Decl .impure) (hs : InternalizeSpec.Decl.Safe (Decl.pushProj decl))
    : ⦃fun _ _ => True⦄ LCNF.Decl.pushProj decl ⦃fun r _ _ => Rel decl r⦄ := by
  have hv :=
    DeclValue.mapCodeM_spec
      (fun c => LCNF.Code.pushProj c)
      Code.pushProj decl.value
      fun c _ => pushProj_code_spec c
  have hi := fun d => InternalizeSpec.Decl.internalize_spec d
  vcgen [LCNF.Decl.pushProj]
  all_goals subst_vars
  all_goals first | exact hs | exact ‹InternalizeSpec.Decl.Renames _ _›

/-- `mapM` relates each element to its result if `f` does. -/
theorem _root_.Array.mapM_rel_spec
    {α β : Type} (xs : Array α) (f : α → CompilerM β) (R : α → β → Prop)
    (hf : ∀ x ∈ xs, ⦃fun _ _ => True⦄ f x ⦃fun r _ _ => R x r⦄)
    : ⦃fun _ _ => True⦄ xs.mapM f ⦃fun r _ _ => AlphaEqv.ListRel R xs.toList r.toList⦄ := by
  rcases xs with ⟨l⟩
  rw [Array.mapM_eq_mapM_toList]
  suffices h : ⦃fun _ _ => True⦄ l.mapM f ⦃fun r _ _ => AlphaEqv.ListRel R l r⦄ by
    dsimp only
    vcgen with finish
  induction l with
  | nil => rw [List.mapM_nil]; vcgen; trivial
  | cons a l ih =>
    have ha := hf a (by simp)
    have hl := ih fun x hx => hf x (by simp at hx ⊢; exact Or.inr hx)
    rw [List.mapM_cons]
    vcgen with finish

theorem pushProj_run_spec_of_safe
    (occurrence : Nat)
    (decls : Array (Decl .impure))
    (hs : ∀ decl ∈ decls, InternalizeSpec.Decl.Safe (Decl.pushProj decl))
    : ⦃fun _ _ => True⦄
      (pushProj occurrence).run decls
      ⦃fun r _ _ => AlphaEqv.ListRel Rel decls.toList r.toList⦄ := by
  unfold LCNF.pushProj
  rw [Pass.mkPerDeclaration_run]
  refine Array.mapM_rel_spec _ _ Rel fun decl hd => ?_
  simp only [checkSystem, pure_bind]
  exact pushProj_decl_spec_of_safe decl (hs decl hd)

/-- A successful run of the pass relates its input to its output by `Rel`. -/
theorem pushProj_run_rel_of_safe
    {occurrence : Nat} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (h : (pushProj occurrence).run decls ctx s = .ok (decls', s'))
    (hs : ∀ decl ∈ decls, InternalizeSpec.Decl.Safe (Decl.pushProj decl))
    : AlphaEqv.ListRel Rel decls.toList decls'.toList := by
  have := CompilerM.triple_iff.1 (pushProj_run_spec_of_safe occurrence decls hs) ctx s trivial
  rw [h] at this
  exact this

end Lean.Compiler.LCNF.PushProjSpec
