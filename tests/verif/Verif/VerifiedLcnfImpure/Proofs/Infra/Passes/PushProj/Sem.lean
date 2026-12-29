module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Safe
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpRenames
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.Axioms

/-!
`pushProj` refines the Impure-level semantics. The relation `TRefines` instantiates `PushClosed` of
`Proofs/Infra/Passes/PushProj/Code.lean`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec.Refine

open Sem InternalizeSpec
open Sem.Impure

/-- `T` refines `S` at the Impure level. -/
def TRefines (S T : Code .impure) : Prop :=
  ∀ sig Δ J ρ t Q, Code.Wp sig Δ J ρ t Q S → Code.Wp sig Δ J ρ t Q T

theorem TRefines.refl (c : Code .impure) : TRefines c c := fun _ _ _ _ _ _ => id

theorem TRefines.trans {a b c : Code .impure} (h₁ : TRefines a b) (h₂ : TRefines b c)
    : TRefines a c := fun sig Δ J ρ t Q h =>
  h₂ sig Δ J ρ t Q (h₁ sig Δ J ρ t Q h)

theorem TRefines.attach (d : CodeDecl .impure) {T T' : Code .impure} (h : TRefines T T')
    : TRefines (attachCodeDecl d T) (attachCodeDecl d T') := by
  intro sig Δ J ρ t Q hw
  cases d with
  | «let» decl =>
    let .let K hK hty hk := hw
    exact .let K hK hty fun t' r hr => h sig Δ J _ t' Q (hk t' r hr)
  | jp decl =>
    simp only [attachCodeDecl] at hw ⊢
    rcases decl with ⟨j, n, ps, ty, b⟩
    exact Code.Wp.jp_of_refine (fun _ _ _ _ _ => id) (fun Jj => h sig Δ _ ρ t Q) hw
  | oset | uset | sset | setTag | inc | dec | del =>
    cases hw <;> constructor <;> first | assumption | exact h sig Δ J _ t Q ‹_›
  | «fun» _ h => nomatch h

theorem TRefines.jpBody
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {ty : Expr} {b b' k : Code .impure}
    (h : TRefines b b')
    : TRefines (.jp ⟨j, n, ps, ty, b⟩ k) (.jp ⟨j, n, ps, ty, b'⟩ k) := fun sig Δ _ _ _ Q hw =>
  Code.Wp.jp_of_refine (fun _ _ _ _ _ => h sig Δ _ _ _ Q) (fun _ => id) hw

theorem TRefines.cases
    {cs : Cases .impure} {alts' : Array (Alt .impure)}
    (h : AltsRel (fun _ => TRefines) cs.alts.toList alts'.toList)
    : TRefines (.cases cs) (.cases (cs.updateAlts alts')) := fun sig Δ J ρ t Q hw =>
  Code.Wp.cases_of_altsRel (R := TRefines) (Cases.typeName_updateAlts ..)
    (by rw [Cases.discr_updateAlts]) (by rw [Cases.alts_updateAlts]; exact h)
    (fun _ _ _ _ hr => hr sig Δ J ρ t Q)
    hw

/-! ## Moving a projection into the alternatives -/

section Sink

variable {b : LetDecl .impure} {cs : Cases .impure} {alts' : Array (Alt .impure)}

theorem sink_impureWp
    {sig : Sigs} {Δ : Env} {t : Impure.Trace} {Q : Impure.Post}
    (hb : IsProj b.value) (hd : cs.discr ≠ b.fvarId)
    (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : ∀ (K : List (CodeDecl .impure)),
      SinkPast b K → (∀ d, CodeDecl.let d ∈ K → IsProj d.value)
        → ∀ (J : JEnv) (ρ : ValEnv) (r : Val),
          r.HasTy b.type → (∀ K' : Impure.Post, K' t r → LetValue.wp sig Δ ρ b.type b.value t K')
            → Code.Wp sig Δ J (ρ.set b.fvarId r) t Q (K.foldr attachCodeDecl (.cases cs))
            → Code.Wp sig Δ J ρ t Q (K.foldr attachCodeDecl (.cases (cs.updateAlts alts')))
  | [], _, _, J, ρ, r, hty, hv, hw => by
    simp only [List.foldr_nil] at hw ⊢
    refine Code.Wp.cases_of_altsRel (Cases.typeName_updateAlts ..)
      (by rw [Cases.discr_updateAlts, ValEnv.set_ne _ _ hd])
      (by rw [Cases.alts_updateAlts]; exact halts)
      (fun a _ a' _ hr hk => ?_)
      hw
    rcases hr with he | ⟨he, hnf⟩
    · rw [he]
      simp only [impureWp_unfold]
      exact hv _ ⟨hty, hk⟩
    · rw [he]; exact (Code.Wp.set_of_not_fv hnf r).1 hk
  | e :: K, hK, hP, J, ρ, r, hty, hv, hw => by
    obtain ⟨d, rfl, hne, hbv, hdv⟩ := hK e List.mem_cons_self
    have hdp := hP d List.mem_cons_self
    simp only [List.foldr_cons, attachCodeDecl, impureWp_unfold] at hw ⊢
    rw [LetValue.wp_congr_env (ρ₂ := ρ) fun y hy => ValEnv.set_ne _ _ (by rintro rfl; exact hdv hy)]
      at hw
    obtain ⟨r', ⟨hty', hk⟩, hdet⟩ := Impure.LetValue.wp_det_of_isProj hdp hw
    refine hdet _ ⟨hty', ?_⟩
    rw [ValEnv.set_comm _ (Ne.symm hne)] at hk
    refine sink_impureWp hb hd halts K
      (fun e' he' => hK e' (List.mem_cons_of_mem _ he'))
      (fun d' hd' => hP d' (List.mem_cons_of_mem _ hd'))
      J _ r hty
      (fun K' hK' => ?_)
      hk
    rw [LetValue.wp_congr_env (ρ₂ := ρ) fun y hy => ValEnv.set_ne _ _ (by rintro rfl; exact hbv hy)]
    exact hv K' hK'

theorem TRefines.sink
    (hb : IsProj b.value)
    {K : List (CodeDecl .impure)}
    (hK : SinkPast b K) (hP : ∀ d, CodeDecl.let d ∈ K → IsProj d.value)
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : TRefines (.let b (K.foldr attachCodeDecl (.cases cs)))
      (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) := by
  intro sig Δ J ρ t Q hw
  simp only [impureWp_unfold] at hw
  obtain ⟨r, ⟨hty, hk⟩, hv⟩ := Impure.LetValue.wp_det_of_isProj hb hw
  exact sink_impureWp hb hd halts K hK hP J ρ r hty hv hk

end Sink

theorem TRefines.pushClosed : PushClosed TRefines := ⟨
  TRefines.refl,
  TRefines.trans,
  TRefines.attach,
  TRefines.jpBody,
  TRefines.cases,
  fun hb hK hP hd halts => TRefines.sink hb hK hP hd halts
⟩

theorem Code.pushProj_trefines {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : TRefines c (PushProjSpec.Code.pushProj c) :=
  Code.pushProj_rel TRefines.pushClosed hyg tc

end Lean.Compiler.LCNF.PushProjSpec.Refine

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine
open Sem.Impure

theorem Decl.pushProj_refines
    {sig : Sigs} {Δ : Env} {decl : Decl .impure}
    (hwf : Decl.WF decl) (htc : Decl.TypesClosed decl)
    {args : List Val} {t : Impure.Trace} {Q : Impure.Post}
    : Decl.wp sig Δ decl args t Q
      → Decl.wp sig Δ (PushProjSpec.Decl.pushProj decl) args t Q :=
  Decl.wp_of_body rfl rfl rfl
    (fun _ hv => ⟨
      _,
      Decl.value_pushProj_code hv,
      Code.pushProj_trefines (hwf.hygienic hv) (htc.code hv) sig Δ _ _ _
    ⟩)
    (fun _ hv => Decl.value_pushProj_extern hv)
    fun _ => id

theorem Rel.refines
    {sig : Sigs} {Δ : Env} {decls : Array (Decl .impure)}
    (hwf : Decls.WF decls) (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (d : Decl .impure) (hd : d ∈ decls)
    (d' : Decl .impure) (hr : Rel d d')
    : d'.name = d.name
      ∧ ∀ args t Q, Decl.wp sig Δ d args t Q → Decl.wp sig Δ d' args t Q := by
  have hdw := hwf.decls d hd
  obtain ⟨hc, hs, -, -⟩ := Decl.pushProj_invariants hdw (htc d hd)
  exact ⟨
    hr.name_eq,
    fun args t Q hw => Impure.Decl.wp_of_renames hr hc hs (Decl.pushProj_refines hdw (htc d hd) hw)
  ⟩

theorem impureModuleOk_pushProj
    {sig : Sigs} {Δ : Env} {decls decls' : Array (Decl .impure)}
    (hwf : Decls.WF decls) (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hrel : AlphaEqv.ListRel Rel decls.toList decls'.toList) (h : ModuleOk sig Δ decls)
    : ModuleOk sig Δ decls' :=
  h.of_listRel hrel (Rel.refines hwf htc) fun _ _ _ hr _ hs => hr.impureSigAgrees hs

end Lean.Compiler.LCNF.PushProjSpec
