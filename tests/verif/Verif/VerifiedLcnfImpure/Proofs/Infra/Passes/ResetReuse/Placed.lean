module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.RRDead
import all Lean.Compiler.LCNF.Basic

/-!
The hypotheses of `Code.ImpureTypedInv.setsFollow` (`Util/SetsFollow.lean`) for the output of
`insertResetReuse`: `Code.RR` keeps what sets store and the discriminants of reference type, and the
`reset`s reset variables that are discriminants of reference type.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

/-! ## Stores and discriminants -/

theorem Code.RR.stores
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RR R W c₁ c₂) (y : FVarId)
    : Code.Stores y c₂ → Code.Stores y c₁ := by
  induction h using
      Code.RR.rec (motive_2 := fun _ _ _ alts₁ alts₂ _ => Alts.Stores y alts₂ → Alts.Stores y alts₁)
    <;> grind [Code.Stores, Alts.Stores]

theorem Alts.RR.hasRefCtor
    {R : Resettable} {W : Tokens} {d : FVarId} {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.RR R W d alts₁ alts₂)
    : Alts.HasRefCtor alts₂ → Alts.HasRefCtor alts₁ :=
  match h with
  | .nil => id
  | .ctorAlt _ _ ha => fun hs => hs.imp id ha.hasRefCtor
  | .default _ ha => ha.hasRefCtor

theorem Code.RR.refDiscr
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RR R W c₁ c₂) (y : FVarId)
    : Code.RefDiscr y c₂ → Code.RefDiscr y c₁ := by
  induction h using
      Code.RR.rec
        (motive_2 := fun R W d alts₁ alts₂ _ =>
          Alts.RR R W d alts₁ alts₂ ∧ (Alts.RefDiscr y alts₂ → Alts.RefDiscr y alts₁))
    <;> grind [Code.RefDiscr, Alts.RefDiscr, Alts.RR.hasRefCtor, Alts.RR]

theorem Alts.hasRefCtor_of_mem {info : CtorInfo} {k : Code .impure} {h : Purity.impure = .impure}
    : ∀ {alts : List (Alt .impure)}, .ctorAlt info k h ∈ alts → info.isRef → Alts.HasRefCtor alts
  | _ :: _, .head _, hi => .inl hi
  | a :: _, .tail _ hm, hi => by
    have := Alts.hasRefCtor_of_mem hm hi
    cases a <;> first | exact .inr this | exact this

mutual

/--
The `reset` targets of `c` are discriminants of reference type in `c`, or recorded in `A` with a
constructor with fields.
-/
theorem Code.ResetsRef.resetsIn {Z : FVarId → Prop}
    : ∀ {c : Code .impure} {A : FVarId → CtorInfo → Prop},
      Code.ResetsRef A c → (∀ x i, A x i → i.isRef → Z x) → (∀ y, Code.RefDiscr y c → Z y)
        → Code.ResetsIn Z c
  | .let decl k, A, h, hA, hZ => ⟨
    fun n x hh hv => by
      obtain ⟨i, hi, hr, -⟩ := h.1 n x hh hv
      exact hA x i hi hr,
    Code.ResetsRef.resetsIn h.2 hA hZ
  ⟩
  | .jp ⟨_, _, _, _, b⟩ k, A, h, hA, hZ => ⟨
    Code.ResetsRef.resetsIn h.1 hA (fun y hy => hZ y (.inl hy)),
    Code.ResetsRef.resetsIn h.2 hA (fun y hy => hZ y (.inr hy))
  ⟩
  | .cases ⟨_, _, d, ⟨alts⟩⟩, A, h, hA, hZ =>
    Alts.ResetsRef.resetsIn (alts₀ := alts) h hA
      (fun y hy => hZ y (.inr hy))
      (fun hr => hZ d (.inl ⟨rfl, hr⟩))
      (fun _ _ _ hm => hm)
  | .oset _ _ _ k _, _, h, hA, hZ
  | .uset _ _ _ k _, _, h, hA, hZ
  | .sset _ _ _ _ _ k _, _, h, hA, hZ
  | .setTag _ _ k _, _, h, hA, hZ
  | .inc _ _ _ _ k _, _, h, hA, hZ
  | .dec _ _ _ _ _ k _, _, h, hA, hZ
  | .del _ k _, _, h, hA, hZ =>
    Code.ResetsRef.resetsIn (c := k) h hA hZ
  | .jmp .., _, _, _, _
  | .return .., _, _, _, _
  | .unreach .., _, _, _, _
  | .fun .., _, _, _, _ =>
    trivial

theorem Alts.ResetsRef.resetsIn {Z : FVarId → Prop} {d : FVarId} {alts₀ : List (Alt .impure)}
    : ∀ {alts : List (Alt .impure)} {A : FVarId → CtorInfo → Prop},
      Alts.ResetsRef A d alts → (∀ x i, A x i → i.isRef → Z x) → (∀ y, Alts.RefDiscr y alts → Z y)
        → (Alts.HasRefCtor alts₀ → Z d)
        → (∀ info k h, .ctorAlt info k h ∈ alts → .ctorAlt info k h ∈ alts₀)
        → Alts.ResetsIn Z alts
  | [], _, _, _, _, _, _ => trivial
  | .ctorAlt info k h :: alts, A, hr, hA, hZ, hd, hm => ⟨
    Code.ResetsRef.resetsIn hr.1
      (fun x i hx hi => by
        rcases hx with ⟨rfl, rfl⟩ | hx
        · exact hd (Alts.hasRefCtor_of_mem (hm _ _ _ (.head _)) hi)
        · exact hA x i hx hi)
      (fun y hy => hZ y (.inl hy)),
    Alts.ResetsRef.resetsIn hr.2 hA
      (fun y hy => hZ y (.inr hy))
      hd
      (fun _ _ _ hm' => hm _ _ _ (.tail _ hm'))
  ⟩
  | .default k :: alts, A, hr, hA, hZ, hd, hm
  | .alt _ _ k _ :: alts, A, hr, hA, hZ, hd, hm => ⟨
    Code.ResetsRef.resetsIn hr.1 hA (fun y hy => hZ y (.inl hy)),
    Alts.ResetsRef.resetsIn hr.2 hA
      (fun y hy => hZ y (.inr hy))
      hd
      (fun _ _ _ hm' => hm _ _ _ (.tail _ hm'))
  ⟩

end

end Lean.Compiler.LCNF.ResetReuseSpec
