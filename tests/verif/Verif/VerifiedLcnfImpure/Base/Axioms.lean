module

public import Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Basic
public import Verif.VerifiedLcnfImpure.Base.Termination

/-!
The update helpers in `Lean.Compiler.LCNF.Basic` are `opaque` constants implemented by unsafe,
pointer-equality-based code. This file states, as axioms, that each of them agrees with the
obvious reference implementation obtained by dropping the pointer-equality shortcut. Likewise, the
`partial def`s of `Basic` that the passes use are opaque constants, and each of them agrees with
a copy of its code that uses well-founded recursion. These axioms are consistent because the opaque
constants have no definitional content. They are the only assumptions about the compiler's code
that the verified passes rely on, together with facts about the opaque `Expr.eqv` and
`Expr.mkData` at the end of the file.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

namespace Ref

def Arg.updateType (arg : Arg pu) (type' : Expr) : Arg pu :=
  match arg with
  | .type _ h => .type type' h
  | _ => unreachable!

def Arg.updateFVar (arg : Arg pu) (fvarId' : FVarId) : Arg pu :=
  match arg with
  | .fvar _ => .fvar fvarId'
  | _ => unreachable!

def LetValue.updateProj (e : LetValue pu) (fvarId' : FVarId) : LetValue pu :=
  match e with
  | .proj s i _ h => .proj s i fvarId' h
  | .sproj i offset _ h => .sproj i offset fvarId' h
  | .uproj i _ h => .uproj i fvarId' h
  | .oproj i _ h => .oproj i fvarId' h
  | _ => unreachable!

def LetValue.updateConst (e : LetValue pu) (declName' : Name) (us' : List Level)
    (args' : Array (Arg pu)) : LetValue pu :=
  match e with
  | .const _ _ _ h => .const declName' us' args' h
  | _ => unreachable!

def LetValue.updateFVar (e : LetValue pu) (fvarId' : FVarId) (args' : Array (Arg pu)) : LetValue pu :=
  match e with
  | .fvar _ _ => .fvar fvarId' args'
  | _ => unreachable!

def LetValue.updateReset (e : LetValue pu) (n' : Nat) (fvarId' : FVarId) : LetValue pu :=
  match e with
  | .reset _ _ h => .reset n' fvarId' h
  | _ => unreachable!

def LetValue.updateReuse (e : LetValue pu) (var' : FVarId) (i' : CtorInfo) (updateHeader' : Bool)
    (args' : Array (Arg pu)) : LetValue pu :=
  match e with
  | .reuse _ _ _ _ h => .reuse var' i' updateHeader' args' h
  | _ => unreachable!

def LetValue.updateFap (e : LetValue pu) (declName' : Name) (args' : Array (Arg pu)) : LetValue pu :=
  match e with
  | .fap _ _ h => .fap declName' args' h
  | _ => unreachable!

def LetValue.updatePap (e : LetValue pu) (declName' : Name) (args' : Array (Arg pu)) : LetValue pu :=
  match e with
  | .pap _ _ h => .pap declName' args' h
  | _ => unreachable!

def LetValue.updateBox (e : LetValue pu) (ty' : Expr) (fvarId' : FVarId) : LetValue pu :=
  match e with
  | .box _ _ h => .box ty' fvarId' h
  | _ => unreachable!

def LetValue.updateUnbox (e : LetValue pu) (fvarId' : FVarId) : LetValue pu :=
  match e with
  | .unbox _ h => .unbox fvarId' h
  | _ => unreachable!

def LetValue.updateIsShared (e : LetValue pu) (fvarId' : FVarId) : LetValue pu :=
  match e with
  | .isShared _ h => .isShared fvarId' h
  | _ => unreachable!

def LetValue.updateArgs (e : LetValue pu) (args' : Array (Arg pu)) : LetValue pu :=
  match e with
  | .const declName us _ h => .const declName us args' h
  | .fvar fvarId _ => .fvar fvarId args'
  | .pap declName _ h => .pap declName args' h
  | .fap declName _ h => .fap declName args' h
  | .ctor info _ h => .ctor info args' h
  | .reuse var info updateHeader _ h => .reuse var info updateHeader args' h
  | _ => unreachable!

def Alt.updateCode (alt : Alt pu) (k' : Code pu) : Alt pu :=
  match alt with
  | .default _ => .default k'
  | .alt ctorName ps _ h => .alt ctorName ps k' h
  | .ctorAlt info _ h => .ctorAlt info k' h

def Alt.updateAlt (alt : Alt pu) (ps' : Array (Param pu)) (k' : Code pu) : Alt pu :=
  match alt with
  | .alt ctorName _ _ h => .alt ctorName ps' k' h
  | _ => unreachable!

def Code.updateAlts (c : Code pu) (alts : Array (Alt pu)) : Code pu :=
  match c with
  | .cases cs => .cases <| cs.updateAlts alts
  | _ => unreachable!

def Code.updateCases (c : Code pu) (resultType : Expr) (discr : FVarId) (alts : Array (Alt pu)) :
    Code pu :=
  match c with
  | .cases cs => .cases <| ⟨cs.typeName, resultType, discr, alts⟩
  | _ => unreachable!

def Code.updateLet (c : Code pu) (decl' : LetDecl pu) (k' : Code pu) : Code pu :=
  match c with
  | .let _ _ => .let decl' k'
  | _ => unreachable!

def Code.updateCont (c : Code pu) (k' : Code pu) : Code pu :=
  match c with
  | .let decl _ => .let decl k'
  | .fun decl _ h => .fun decl k' h
  | .jp decl _ => .jp decl k'
  | .oset fvarId offset y _ h => .oset fvarId offset y k' h
  | .sset fvarId i offset y ty _ h => .sset fvarId i offset y ty k' h
  | .uset fvarId offset y _ h => .uset fvarId offset y k' h
  | .setTag fvarId cidx _ h => .setTag fvarId cidx k' h
  | .inc fvarId n check persistent _ h => .inc fvarId n check persistent k' h
  | .dec fvarId n check persistent o _ h => .dec fvarId n check persistent o k' h
  | .del fvarId _ h => .del fvarId k' h
  | _ => unreachable!

def Code.updateFun (c : Code pu) (decl' : FunDecl pu) (k' : Code pu) : Code pu :=
  match c with
  | .fun _ _ h => .fun decl' k' h
  | .jp _ _ => .jp decl' k'
  | _ => unreachable!

def Code.updateReturn (c : Code pu) (fvarId' : FVarId) : Code pu :=
  match c with
  | .return _ => .return fvarId'
  | _ => unreachable!

def Code.updateJmp (c : Code pu) (fvarId' : FVarId) (args' : Array (Arg pu)) : Code pu :=
  match c with
  | .jmp _ _ => .jmp fvarId' args'
  | _ => unreachable!

def Code.updateUnreach (c : Code pu) (type' : Expr) : Code pu :=
  match c with
  | .unreach _ => .unreach type'
  | _ => unreachable!

def Code.updateOset (c : Code pu) (fvarId' : FVarId) (i' : Nat) (y' : Arg pu) (k' : Code pu) :
    Code pu :=
  match c with
  | .oset _ _ _ _ h => .oset fvarId' i' y' k' h
  | _ => unreachable!

def Code.updateSset (c : Code pu) (fvarId' : FVarId) (i' : Nat) (offset' : Nat) (y' : FVarId)
    (ty' : Expr) (k' : Code pu) : Code pu :=
  match c with
  | .sset _ _ _ _ _ _ h => .sset fvarId' i' offset' y' ty' k' h
  | _ => unreachable!

def Code.updateUset (c : Code pu) (fvarId' : FVarId) (i' : Nat) (y' : FVarId) (k' : Code pu) :
    Code pu :=
  match c with
  | .uset _ _ _ _ h => .uset fvarId' i' y' k' h
  | _ => unreachable!

def Code.updateSetTag (c : Code pu) (fvarId' : FVarId) (cidx' : Nat) (k' : Code pu) : Code pu :=
  match c with
  | .setTag _ _ _ h => .setTag fvarId' cidx' k' h
  | _ => unreachable!

def Code.updateInc (c : Code pu) (fvarId' : FVarId) (n' : Nat) (check' : Bool) (persistent' : Bool)
    (k' : Code pu) : Code pu :=
  match c with
  | .inc _ _ _ _ _ h => .inc fvarId' n' check' persistent' k' h
  | _ => unreachable!

def Code.updateDec (c : Code pu) (fvarId' : FVarId) (n' : Nat) (check' : Bool) (persistent' : Bool)
    (objs?' : Option Nat) (k' : Code pu) : Code pu :=
  match c with
  | .dec _ _ _ _ _ _ h => .dec fvarId' n' check' persistent' objs?' k' h
  | _ => unreachable!

def Code.updateDel (c : Code pu) (fvarId' : FVarId) (k' : Code pu) : Code pu :=
  match c with
  | .del _ _ h => .del fvarId' k' h
  | _ => unreachable!

def Param.updateCore (p : Param pu) (type : Expr) : Param pu :=
  { p with type }

def LetDecl.updateCore (decl : LetDecl pu) (type : Expr) (value : LetValue pu) : LetDecl pu :=
  { decl with type, value }

def FunDecl.updateCore (decl : FunDecl pu) (type : Expr) (params : Array (Param pu))
    (value : Code pu) : FunDecl pu :=
  ⟨decl.fvarId, decl.binderName, params, type, value⟩

def collectType (e : Expr) : FVarIdHashSet → FVarIdHashSet :=
  if e.hasFVar then
    match e with
    | .forallE _ d b _ => collectType b ∘ collectType d
    | .lam _ d b _     => collectType b ∘ collectType d
    | .app f a         => collectType f ∘ collectType a
    | .fvar fvarId     => fun s => s.insert fvarId
    | .mdata _ b       => collectType b
    | .proj .. | .letE .. => unreachable!
    | _                => id
  else
    id

def collectArg (arg : Arg pu) (s : FVarIdHashSet) : FVarIdHashSet :=
  match arg with
  | .erased => s
  | .fvar fvarId => s.insert fvarId
  | .type e _ => collectType e s

def collectArgs (args : Array (Arg pu)) (s : FVarIdHashSet) : FVarIdHashSet :=
  args.foldl (init := s) fun s arg => collectArg arg s

def collectLetValue (e : LetValue pu) (s : FVarIdHashSet) : FVarIdHashSet :=
  match e with
  | .fvar fvarId args => collectArgs args <| s.insert fvarId
  | .const _ _ args _ | .pap _ args _ | .fap _ args _ | .ctor _ args _  => collectArgs args s
  | .proj _ _ fvarId _ | .sproj _ _ fvarId _ | .uproj _ fvarId _ | .oproj _ fvarId _
  | .reset _ fvarId _  | .box _ fvarId _ | .unbox fvarId _ | .isShared fvarId _ => s.insert fvarId
  | .lit .. | .erased => s
  | .reuse fvarId _ _ args _ => collectArgs args <| s.insert fvarId

def collectParams (ps : Array (Param pu)) (s : FVarIdHashSet) : FVarIdHashSet :=
  ps.foldl (init := s) fun s p => collectType p.type s

mutual
def FunDecl.collectUsed (decl : FunDecl pu) (s : FVarIdHashSet := {}) : FVarIdHashSet :=
  Code.collectUsed decl.value <| collectParams decl.params <| collectType decl.type s
termination_by sizeOf decl

def Code.collectUsed (code : Code pu) (s : FVarIdHashSet := {}) : FVarIdHashSet :=
  match code with
  | .let decl k => Code.collectUsed k <| collectLetValue decl.value <| collectType decl.type s
  | .jp decl k | .fun decl k _ => Code.collectUsed k <| FunDecl.collectUsed decl s
  | .cases c =>
    c.alts.foldl (init := collectType c.resultType (s.insert c.discr)) fun s alt =>
      match _h : alt with
      | .default k | .ctorAlt _ k _  => Code.collectUsed k s
      | .alt _ ps k _ => Code.collectUsed k <| collectParams ps s
  | .return fvarId => s.insert fvarId
  | .unreach type => collectType type s
  | .jmp fvarId args => collectArgs args <| s.insert fvarId
  | .sset fvarId _ _ y _ k _ | .uset fvarId _ y k _ =>
    let s := s.insert fvarId
    let s := s.insert y
    Code.collectUsed k s
  | .oset fvarId _ y k _ =>
    let s := s.insert fvarId
    let s := if let .fvar y := y then s.insert y else s
    Code.collectUsed k s
  | .inc (fvarId := fvarId) (k := k) .. | .dec (fvarId := fvarId) (k := k) ..
  | .del (fvarId := fvarId) (k := k) .. | .setTag (fvarId := fvarId) (k := k) .. =>
    Code.collectUsed k <| s.insert fvarId
termination_by sizeOf code
end

def CodeDecl.collectUsed (codeDecl : CodeDecl pu) (s : FVarIdHashSet := ∅) : FVarIdHashSet :=
  match codeDecl with
  | .let decl => collectLetValue decl.value <| collectType decl.type s
  | .jp decl | .fun decl _ => FunDecl.collectUsed decl s
  | .sset (fvarId := fvarId) (y := y) .. | .uset (fvarId := fvarId) (y := y) .. =>
    s.insert fvarId |>.insert y
  | .oset (fvarId := fvarId) (y := y) .. =>
    let s := s.insert fvarId
    if let .fvar y := y then s.insert y else s
  | .inc (fvarId := fvarId) .. | .dec (fvarId := fvarId) .. | .setTag (fvarId := fvarId) ..
  | .del (fvarId := fvarId) .. => s.insert fvarId

def Code.forM [Monad m] (c : Code pu) (f : Code pu → m Unit) : m Unit :=
  go c
where
  go (c : Code pu) : m Unit := do
    f c
    match c with
    | .let (k := k) .. | .oset (k := k) .. | .sset (k := k) .. | .uset (k := k) .. | .inc (k := k) ..
    | .dec (k := k) .. | .setTag (k := k) .. | .del (k := k) .. => go k
    | .fun decl k _ | .jp decl k => go decl.value; go k
    | .cases c => c.alts.forM fun alt => go alt.getCode
    | .unreach .. | .return .. | .jmp .. => return ()
  termination_by sizeOf c

mutual

def Code.beq (c₁ c₂ : Code pu) : Bool :=
  match c₁, c₂ with
  | .let d₁ k₁, .let d₂ k₂ => d₁ == d₂ && Code.beq k₁ k₂
  | .fun d₁ k₁ _, .fun d₂ k₂ _
  | .jp d₁ k₁, .jp d₂ k₂ => FunDecl.beq d₁ d₂ && Code.beq k₁ k₂
  | .cases c₁, .cases c₂ => Cases.beq c₁ c₂
  | .jmp j₁ as₁, .jmp j₂ as₂ => j₁ == j₂ && as₁ == as₂
  | .return r₁, .return r₂ => r₁ == r₂
  | .unreach t₁, .unreach t₂ => t₁ == t₂
  | .oset v₁ i₁ y₁ k₁ _, .oset v₂ i₂ y₂ k₂ _ =>
    v₁ == v₂ && i₁ == i₂ && y₁ == y₂ && Code.beq k₁ k₂
  | .uset v₁ i₁ y₁ k₁ _, .uset v₂ i₂ y₂ k₂ _ =>
    v₁ == v₂ && i₁ == i₂ && y₁ == y₂ && Code.beq k₁ k₂
  | .sset v₁ i₁ o₁ y₁ ty₁ k₁ _, .sset v₂ i₂ o₂ y₂ ty₂ k₂ _ =>
    v₁ == v₂ && i₁ == i₂ && o₁ == o₂ && y₁ == y₂ && ty₁ == ty₂ && Code.beq k₁ k₂
  | .setTag v₁ c₁ k₁ _, .setTag v₂ c₂ k₂ _ =>
    v₁ == v₂ && c₁ == c₂ && Code.beq k₁ k₂
  | .inc v₁ n₁ c₁ p₁ k₁ _, .inc v₂ n₂ c₂ p₂ k₂ _ =>
    v₁ == v₂ && n₁ == n₂ && c₁ == c₂ && p₁ == p₂ && Code.beq k₁ k₂
  | .dec v₁ n₁ c₁ p₁ o₁ k₁ _, .dec v₂ n₂ c₂ p₂ o₂ k₂ _ =>
    v₁ == v₂ && n₁ == n₂ && c₁ == c₂ && p₁ == p₂ && o₁ == o₂ && Code.beq k₁ k₂
  | .del v₁ k₁ _, .del v₂ k₂ _ =>
    v₁ == v₂ && Code.beq k₁ k₂
  | _, _ => false
termination_by sizeOf c₁

def FunDecl.beq (d₁ d₂ : FunDecl pu) : Bool :=
  match d₁, d₂ with
  | ⟨f₁, n₁, ps₁, t₁, v₁⟩, ⟨f₂, n₂, ps₂, t₂, v₂⟩ =>
    f₁ == f₂ && n₁ == n₂ && ps₁ == ps₂ && t₁ == t₂ && Code.beq v₁ v₂
termination_by sizeOf d₁

def Cases.beq (c₁ c₂ : Cases pu) : Bool :=
  match c₁, c₂ with
  | ⟨tn₁, rt₁, d₁, ⟨alts₁⟩⟩, ⟨tn₂, rt₂, d₂, ⟨alts₂⟩⟩ =>
    rt₁ == rt₂ && d₁ == d₂ && tn₁ == tn₂ && Alts.beq alts₁ alts₂
termination_by sizeOf c₁

def Alts.beq (alts₁ alts₂ : List (Alt pu)) : Bool :=
  match alts₁, alts₂ with
  | [], [] => true
  | a₁ :: as₁, a₂ :: as₂ => Alt.beq a₁ a₂ && Alts.beq as₁ as₂
  | _, _ => false
termination_by sizeOf alts₁

def Alt.beq (a₁ a₂ : Alt pu) : Bool :=
  match a₁, a₂ with
  | .default k₁, .default k₂ => Code.beq k₁ k₂
  | .alt c₁ ps₁ k₁ _, .alt c₂ ps₂ k₂ _ => c₁ == c₂ && ps₁ == ps₂ && Code.beq k₁ k₂
  | .ctorAlt i₁ k₁ _, .ctorAlt i₂ k₂ _ => i₁ == i₂ && Code.beq k₁ k₂
  | _, _ => false
termination_by sizeOf a₁

end

end Ref

@[simp] axiom Arg.updateType!_eq (arg : Arg pu) (type' : Expr) :
    arg.updateType! type' = Ref.Arg.updateType arg type'
@[simp] axiom Arg.updateFVar!_eq (arg : Arg pu) (fvarId' : FVarId) :
    arg.updateFVar! fvarId' = Ref.Arg.updateFVar arg fvarId'
@[simp] axiom LetValue.updateProj!_eq (e : LetValue pu) (fvarId' : FVarId) :
    e.updateProj! fvarId' = Ref.LetValue.updateProj e fvarId'
@[simp] axiom LetValue.updateConst!_eq (e : LetValue pu) (declName' : Name) (us' : List Level)
    (args' : Array (Arg pu)) :
    e.updateConst! declName' us' args' = Ref.LetValue.updateConst e declName' us' args'
@[simp] axiom LetValue.updateFVar!_eq (e : LetValue pu) (fvarId' : FVarId) (args' : Array (Arg pu)) :
    e.updateFVar! fvarId' args' = Ref.LetValue.updateFVar e fvarId' args'
@[simp] axiom LetValue.updateReset!_eq (e : LetValue pu) (n' : Nat) (fvarId' : FVarId) :
    e.updateReset! n' fvarId' = Ref.LetValue.updateReset e n' fvarId'
@[simp] axiom LetValue.updateReuse!_eq (e : LetValue pu) (var' : FVarId) (i' : CtorInfo)
    (updateHeader' : Bool) (args' : Array (Arg pu)) :
    e.updateReuse! var' i' updateHeader' args' = Ref.LetValue.updateReuse e var' i' updateHeader' args'
@[simp] axiom LetValue.updateFap!_eq (e : LetValue pu) (declName' : Name) (args' : Array (Arg pu)) :
    e.updateFap! declName' args' = Ref.LetValue.updateFap e declName' args'
@[simp] axiom LetValue.updatePap!_eq (e : LetValue pu) (declName' : Name) (args' : Array (Arg pu)) :
    e.updatePap! declName' args' = Ref.LetValue.updatePap e declName' args'
@[simp] axiom LetValue.updateBox!_eq (e : LetValue pu) (ty' : Expr) (fvarId' : FVarId) :
    e.updateBox! ty' fvarId' = Ref.LetValue.updateBox e ty' fvarId'
@[simp] axiom LetValue.updateUnbox!_eq (e : LetValue pu) (fvarId' : FVarId) :
    e.updateUnbox! fvarId' = Ref.LetValue.updateUnbox e fvarId'
@[simp] axiom LetValue.updateIsShared!_eq (e : LetValue pu) (fvarId' : FVarId) :
    e.updateIsShared! fvarId' = Ref.LetValue.updateIsShared e fvarId'
@[simp] axiom LetValue.updateArgs!_eq (e : LetValue pu) (args' : Array (Arg pu)) :
    e.updateArgs! args' = Ref.LetValue.updateArgs e args'
@[simp] axiom Alt.updateCode_eq (alt : Alt pu) (k' : Code pu) :
    alt.updateCode k' = Ref.Alt.updateCode alt k'
@[simp] axiom Alt.updateAlt!_eq (alt : Alt pu) (ps' : Array (Param pu)) (k' : Code pu) :
    alt.updateAlt! ps' k' = Ref.Alt.updateAlt alt ps' k'
@[simp] axiom Code.updateAlts!_eq (c : Code pu) (alts : Array (Alt pu)) :
    c.updateAlts! alts = Ref.Code.updateAlts c alts
@[simp] axiom Code.updateCases!_eq (c : Code pu) (resultType : Expr) (discr : FVarId)
    (alts : Array (Alt pu)) :
    c.updateCases! resultType discr alts = Ref.Code.updateCases c resultType discr alts
@[simp] axiom Code.updateLet!_eq (c : Code pu) (decl' : LetDecl pu) (k' : Code pu) :
    c.updateLet! decl' k' = Ref.Code.updateLet c decl' k'
@[simp] axiom Code.updateCont!_eq (c : Code pu) (k' : Code pu) :
    c.updateCont! k' = Ref.Code.updateCont c k'
@[simp] axiom Code.updateFun!_eq (c : Code pu) (decl' : FunDecl pu) (k' : Code pu) :
    c.updateFun! decl' k' = Ref.Code.updateFun c decl' k'
@[simp] axiom Code.updateReturn!_eq (c : Code pu) (fvarId' : FVarId) :
    c.updateReturn! fvarId' = Ref.Code.updateReturn c fvarId'
@[simp] axiom Code.updateJmp!_eq (c : Code pu) (fvarId' : FVarId) (args' : Array (Arg pu)) :
    c.updateJmp! fvarId' args' = Ref.Code.updateJmp c fvarId' args'
@[simp] axiom Code.updateUnreach!_eq (c : Code pu) (type' : Expr) :
    c.updateUnreach! type' = Ref.Code.updateUnreach c type'
@[simp] axiom Code.updateOset!_eq (c : Code pu) (fvarId' : FVarId) (i' : Nat) (y' : Arg pu)
    (k' : Code pu) :
    c.updateOset! fvarId' i' y' k' = Ref.Code.updateOset c fvarId' i' y' k'
@[simp] axiom Code.updateSset!_eq (c : Code pu) (fvarId' : FVarId) (i' : Nat) (offset' : Nat)
    (y' : FVarId) (ty' : Expr) (k' : Code pu) :
    c.updateSset! fvarId' i' offset' y' ty' k' = Ref.Code.updateSset c fvarId' i' offset' y' ty' k'
@[simp] axiom Code.updateUset!_eq (c : Code pu) (fvarId' : FVarId) (i' : Nat) (y' : FVarId)
    (k' : Code pu) :
    c.updateUset! fvarId' i' y' k' = Ref.Code.updateUset c fvarId' i' y' k'
@[simp] axiom Code.updateSetTag!_eq (c : Code pu) (fvarId' : FVarId) (cidx' : Nat) (k' : Code pu) :
    c.updateSetTag! fvarId' cidx' k' = Ref.Code.updateSetTag c fvarId' cidx' k'
@[simp] axiom Code.updateInc!_eq (c : Code pu) (fvarId' : FVarId) (n' : Nat) (check' : Bool)
    (persistent' : Bool) (k' : Code pu) :
    c.updateInc! fvarId' n' check' persistent' k' = Ref.Code.updateInc c fvarId' n' check' persistent' k'
@[simp] axiom Code.updateDec!_eq (c : Code pu) (fvarId' : FVarId) (n' : Nat) (check' : Bool)
    (persistent' : Bool) (objs?' : Option Nat) (k' : Code pu) :
    c.updateDec! fvarId' n' check' persistent' objs?' k' =
      Ref.Code.updateDec c fvarId' n' check' persistent' objs?' k'
@[simp] axiom Code.updateDel!_eq (c : Code pu) (fvarId' : FVarId) (k' : Code pu) :
    c.updateDel! fvarId' k' = Ref.Code.updateDel c fvarId' k'
@[simp] axiom Param.updateCore_eq (p : Param pu) (type : Expr) :
    p.updateCore type = Ref.Param.updateCore p type
@[simp] axiom LetDecl.updateCore_eq (decl : LetDecl pu) (type : Expr) (value : LetValue pu) :
    decl.updateCore type value = Ref.LetDecl.updateCore decl type value
@[simp] axiom FunDecl.updateCore_eq (decl : FunDecl pu) (type : Expr) (params : Array (Param pu))
    (value : Code pu) :
    decl.updateCore type params value = Ref.FunDecl.updateCore decl type params value

/-!
`FunDecl.collectUsed` and `Code.collectUsed` are `partial def`s, so they are opaque
constants as well. `CodeDecl.collectUsed` is not partial, but it calls the private partial
`collectType`, which cannot be named here. Each of them agrees with the total reference
implementation above, which is the same code with well-founded recursion (the private helpers of
`collectUsed` are copied into `Ref` as well).
-/

@[simp] axiom FunDecl.collectUsed_eq (decl : FunDecl pu) (s : FVarIdHashSet) :
    decl.collectUsed s = Ref.FunDecl.collectUsed decl s
@[simp] axiom Code.collectUsed_eq (code : Code pu) (s : FVarIdHashSet) :
    code.collectUsed s = Ref.Code.collectUsed code s
@[simp] axiom CodeDecl.collectUsed_eq (codeDecl : CodeDecl pu) (s : FVarIdHashSet) :
    codeDecl.collectUsed s = Ref.CodeDecl.collectUsed codeDecl s

/-!
`Code.forM` is a `partial def` as well, and agrees with the total reference implementation above.
-/

@[simp] axiom Code.forM_eq {m : Type → Type u} [Monad m] (c : Code pu) (f : Code pu → m Unit) :
    c.forM f = Ref.Code.forM c f

/-!
`==` on `Code` and `FunDecl` is the opaque `Code.beq` and `FunDecl.beq`, implemented by the
structural comparisons `eqImp` and `eqFunDecl` (with `eqCases` and `eqAlt`), which return `true` early
if both arguments are pointer equal. They agree with the reference implementations above, which drop
that shortcut (structural comparison is reflexive, as `==` on all field types is, see `exprBEq_refl`)
and compare the alternatives of a `cases` by recursion on lists, as `Array.isEqv` does elementwise
after comparing the sizes.
-/

@[simp] axiom Code.beq_eq (c₁ c₂ : Code pu) : Code.beq c₁ c₂ = Ref.Code.beq c₁ c₂
@[simp] axiom FunDecl.beq_eq (d₁ d₂ : FunDecl pu) : FunDecl.beq d₁ d₂ = Ref.FunDecl.beq d₁ d₂

/-!
`String.Internal.append` is the opaque string concatenation implemented in C++ by
`lean_string_append`, used by `Name.appendIndexAfter` for the names of auxiliary declarations.
-/

@[simp] axiom String.Internal.append_eq (s t : String) : String.Internal.append s t = s ++ t

/-!
`==` on `Expr` is the opaque `Expr.eqv`, implemented in C++ by `lean_expr_eqv`, which decides
alpha equivalence. The following facts hold for that implementation.
-/

axiom exprBEq_refl (e : Expr) : (e == e) = true

axiom exprBEq_symm (e₁ e₂ : Expr) : (e₁ == e₂) = (e₂ == e₁)

axiom exprBEq_const (n : Name) (us : List Level) (e : Expr) :
    (Expr.const n us == e) = true → e = .const n us

/-!
The cached data of an `Expr`, which includes the `hasFVar` flag, is computed by the opaque
`Expr.mkData`, implemented in C++ by `lean_expr_mk_data`. A constant is built with the default
flags, so it has no free variables.
-/

axiom Expr.hasFVar_const (n : Name) (us : List Level) : (Expr.const n us).hasFVar = false

/-!
`PersistentHashSet.insert` and `PersistentHashSet.contains` are implemented by the `partial`
functions `PersistentHashMap.insertAux` and `PersistentHashMap.containsAux`, so they are opaque.
`insertResetReuse` keeps the variables it must not reset again in a `PersistentHashSet FVarId`.
-/

/-- The `partial` implementation of `PersistentHashSet` finds the inserted variable and keeps the
others. -/
axiom PersistentHashSet.contains_insert_fvarId (s : PersistentHashSet FVarId) (x y : FVarId) :
    (s.insert x).contains y = (y == x || s.contains y)

/-- The `partial` implementation of `PersistentHashSet` finds nothing in the empty set. -/
axiom PersistentHashSet.contains_empty_fvarId (y : FVarId) :
    (({} : PersistentHashSet FVarId).contains y) = false

end Lean.Compiler.LCNF
