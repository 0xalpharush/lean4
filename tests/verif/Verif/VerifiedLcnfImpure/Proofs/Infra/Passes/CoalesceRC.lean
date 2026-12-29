module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Semantics.Builtins
public import Verif.VerifiedLcnfImpure.Semantics.Generic.Builtins
public import Verif.VerifiedLcnfImpure.Passes.CoalesceRC
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Correct
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Pass
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Exchange
import all Lean.Compiler.LCNF.Basic

/-!
The `coalesceRC` pass (`coalesceRC_correct`): factored into
1. pure `inc`/`dec` coalescing (`d_coal`), which preserves `Decls.WF`, `Decl.ImpureTypesKnown`,
   `Decl.RcTypedTok`, `SigsKept`, `Decls.NullaryIn`, and `Impure.ModuleOk`; and
2. bottom-up array-exchange coalescing (`coalesceArrayExchange?`), which preserves `Decls.WF`,
   `Decl.ImpureTypesKnown`, `StoreEq`, `NGLe`/`NGenFresh`, declaration names/signatures, and
   refines `d_coal` at the Heap level under `Heap.Env.withBuiltins` given `BuiltinSigsAgree`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

/--
Factored correctness summary for `coalesceRC.run d ctx s = .ok (d', s')` via the intermediate
RC-coalesced module `d_coal` (before array-exchange coalescing).
-/
structure CoalesceRCOut
    (d : Array (Decl .impure)) (s : CompilerM.State)
    (d_coal d' : Array (Decl .impure)) (s' : CompilerM.State) : Prop where
  coal_wf : Decls.WF d_coal
  coal_impureTypesKnown : ∀ x ∈ d_coal, Decl.ImpureTypesKnown x
  coal_typed : ∀ x ∈ d_coal, Decl.RcTypedTok s.sigs x
  coal_sigsKept : SigsKept d d_coal
  coal_nullaryIn : ∀ P, Decls.NullaryIn P d → Decls.NullaryIn P d_coal
  coal_impureOk : ∀ Δ, Impure.ModuleOk s.sigs Δ d → Impure.ModuleOk s.sigs Δ d_coal
  wf : Decls.WF d'
  impureTypesKnown : ∀ x ∈ d', Decl.ImpureTypesKnown x
  store : StoreEq s s'
  ngle : NGLe s.ngen s'.ngen
  ngenFresh : ∀ x ∈ d', NGenFresh s'.ngen x
  sigs : d'.toList.map (fun x => (x.name, x.params, x.type)) =
    d_coal.toList.map (fun x => (x.name, x.params, x.type))
  names : ∀ x ∈ d, ∃ x' ∈ d', x'.name = x.name
  heapOk : BuiltinSigsAgree s.impureSigs →
    ∀ Δ₀, Heap.ModuleOk s.sigs (Heap.Env.withBuiltins Δ₀) d_coal →
      Heap.ModuleOk s.sigs (Heap.Env.withBuiltins Δ₀) d'

private theorem decl_coal_ngenFresh {g : NameGenerator} {x : Decl .impure}
    (h : NGenFresh g x) : NGenFresh g (CoalSpec.Decl.coal x) := by
  intro y hy i hi
  apply h y _ i hi
  simp only [Decl.vars, CoalSpec.Decl.coal, List.mem_append] at hy ⊢
  rcases hy with hp | hb
  · exact .inl hp
  · right
    cases hv : x.value with
    | code c =>
      simp only [DeclValue.mapCode, hv] at hb
      simpa [(CoalSpec.coal_rel (fun _ => 0) (fun _ => 0) c).binders] using hb
    | extern e =>
      simp only [DeclValue.mapCode, hv] at hb
      exact hb

theorem coalesceRC_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : coalesceRC.run d ctx s = .ok (d', s'))
    (hwf : Decls.WF d)
    (htk : ∀ x ∈ d, Decl.ImpureTypesKnown x)
    (hty : ∀ x ∈ d, Decl.RcTypedTok s.sigs x)
    (hng : ∀ x ∈ d, NGenFresh s.ngen x) :
    ∃ d_coal : Array (Decl .impure), CoalesceRCOut d s d_coal d' s' := by
  rw [coalesceRC_run_eq_exch] at h
  let d_coal := d.map CoalSpec.Decl.coal
  have hcoal_wf : Decls.WF d_coal := CoalSpec.coal_wf hwf
  have hcoal_tk : ∀ x ∈ d_coal, Decl.ImpureTypesKnown x := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := CoalSpec.coal_mem hx'
    exact CoalSpec.Decl.coal_impureTypesKnown (htk x hx)
  have hcoal_ty : ∀ x ∈ d_coal, Decl.RcTypedTok s.sigs x := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := CoalSpec.coal_mem hx'
    exact CoalSpec.Decl.coal_rcTypedTok (hwf.decls x hx) (hty x hx)
  have hcoal_ng : ∀ x ∈ d_coal, NGenFresh s.ngen x := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := CoalSpec.coal_mem hx'
    exact decl_coal_ngenFresh (hng x hx)
  have hcoal_sigs : SigsKept d d_coal := by
    refine ⟨by simp [d_coal, Function.comp_def, CoalSpec.Decl.coal], fun x' hx' ⟨hsz, c', hv'⟩ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := CoalSpec.coal_mem hx'
    obtain ⟨c, hv, -⟩ := CoalSpec.Decl.coal_code hv'
    exact ⟨x, hx, rfl, hsz, c, hv⟩
  have hcoal_null : ∀ P, Decls.NullaryIn P d → Decls.NullaryIn P d_coal := by
    intro P hP x' hx' c' hv'
    obtain ⟨x, hx, rfl⟩ := CoalSpec.coal_mem hx'
    obtain ⟨c, hv, hr⟩ := CoalSpec.Decl.coal_code hv'
    exact hr.nullaryIn (hP x hx c hv)
  have hcoal_impureOk : ∀ Δ, Impure.ModuleOk s.sigs Δ d → Impure.ModuleOk s.sigs Δ d_coal := by
    intro Δ hp
    refine ⟨fun x' hx' args t Q hΔ => ?_, fun x' hx' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := CoalSpec.coal_mem hx'
      exact CoalSpec.Decl.coal_impureWp (hp.1 x hx args t Q hΔ)
    · obtain ⟨x, hx, rfl⟩ := CoalSpec.coal_mem hx'
      exact hp.2 x hx
  obtain ⟨hwf', htk', hst, hngle, hng', hsigs', hnames', hheap'⟩ :=
    CoalSpec.exchDecls_correct h hcoal_wf hcoal_tk hcoal_ng
  refine ⟨d_coal, {
    coal_wf := hcoal_wf
    coal_impureTypesKnown := hcoal_tk
    coal_typed := hcoal_ty
    coal_sigsKept := hcoal_sigs
    coal_nullaryIn := hcoal_null
    coal_impureOk := hcoal_impureOk
    wf := hwf'
    impureTypesKnown := htk'
    store := hst
    ngle := hngle
    ngenFresh := hng'
    sigs := hsigs'
    names := fun x hx =>
      hnames' (CoalSpec.Decl.coal x) (Array.mem_map.2 ⟨x, hx, rfl⟩)
    heapOk := hheap'
  }⟩

end Lean.Compiler.LCNF
