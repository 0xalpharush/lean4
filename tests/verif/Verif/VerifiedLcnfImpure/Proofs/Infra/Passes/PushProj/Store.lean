module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.KeepsStore
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM

/-!
`pushProj` keeps the store (`pushProj_storeEq`): it only changes the local context, the name
generator and the binder name index.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec

open CompilerM

theorem Code.pushProj_keepsStore
    : ∀ (c : Code .impure) (fuel : Nat), KeepsStore (LCNF.Code.pushProj c fuel) := by
  apply LCNF.Code.pushProj.induct
    (motive1 := fun c decls fuel => KeepsStore (LCNF.Code.pushProj.go c decls fuel))
    (motive2 := fun c decls fuel => KeepsStore (LCNF.Cases.pushProjs c decls fuel))
    (motive3 := fun c fuel => KeepsStore (LCNF.Code.pushProj c fuel))
  case case2 =>
    intro decls fuel decl k ihv ihk
    rw [LCNF.Code.pushProj.go]
    exact KeepsStore.bind ihv fun _ =>
      KeepsStore.bind (KeepsStore.bind (KeepsStore.modifyLCtx _) fun _ => KeepsStore.pure _)
        fun _ => ihk _
  case case14 =>
    intro c decls fuel ih
    rw [LCNF.Cases.pushProjs]
    simp only []
    have hgo :=
      pushProjs_go_eq _ decls rfl (c.alts.map fun _ => #[]) (c.alts.map (·.getCode.collectUsed)) #[]
        (({} : FVarIdHashSet) |>.insert c.discr) c.alts (by simp)
    rw [attachAlts_empty] at hgo
    rw [hgo]
    refine KeepsStore.bind (KeepsStore.pure _) fun _ => ?_
    split
    · rw [Array.mapMonoM_eq_mapM]
      refine KeepsStore.bind (KeepsStore.mapM _ fun alt _ => ?_) fun _ => KeepsStore.pure _
      rw [Alt.mapCodeM_eq]
      exact KeepsStore.bind (ih alt) fun _ => KeepsStore.pure _
    · exact KeepsStore.throwError_ _
  case case15 =>
    intro code fuel ih
    rw [LCNF.Code.pushProj]
    exact ih
  all_goals
    intros
    rw [LCNF.Code.pushProj.go]
    first | assumption | exact KeepsStore.pure _

theorem Decl.pushProj_keepsStore (d : Decl .impure) : KeepsStore (LCNF.Decl.pushProj d) := by
  unfold LCNF.Decl.pushProj DeclValue.mapCodeM
  refine KeepsStore.bind ?_ fun _ => KeepsStore.internalize _ _ _
  split
  · exact KeepsStore.bind (Code.pushProj_keepsStore _ _) fun _ => KeepsStore.pure _
  · exact KeepsStore.pure _

end Lean.Compiler.LCNF.PushProjSpec

namespace Lean.Compiler.LCNF

theorem pushProj_storeEq
    {occurrence : Nat} {d d' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (h : (pushProj occurrence).run d ctx s = .ok (d', s'))
    : StoreEq s s' := by
  unfold pushProj at h
  rw [Pass.mkPerDeclaration_run] at h
  exact CompilerM.KeepsStore.mapM _
    (fun x _ =>
      CompilerM.KeepsStore.bind (CompilerM.KeepsStore.pure _) fun _ =>
        PushProjSpec.Decl.pushProj_keepsStore x)
    ctx s d' s' h

end Lean.Compiler.LCNF
