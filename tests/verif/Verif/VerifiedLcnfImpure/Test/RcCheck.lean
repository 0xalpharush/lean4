import Verif.VerifiedLcnfImpure.Test.Serialize

/-!
An executable approximation of the ownership typing `Sem.RcTyped`, run on the outputs of
`explicitRc` recorded by `Test/Dump.lean`. It follows the rules of the judgment, choosing the
context of a join point as the agreement of the contexts at its jumps, and the parents of a borrowed
join point parameter as the union of the parents of the arguments in scope of the join point. It is
only a test of the judgment against the code that `explicitRc` produces, and not verified.

`Test/RcCheckDump.lean` runs it on the dump, `Test/RcCorpus.lean` on library modules.
-/

open Lean Compiler LCNF Ser ImpureType

namespace VerifRcCheck

inductive Mode where
  | nonref
  | obj (n : Nat) (excl : Bool) (back : Option (List FVarId))
  | persistent
  | token
  deriving BEq, Inhabited

def Mode.isOwned : Mode → Bool
  | .obj (_ + 1) .. | .token => true
  | _ => false

def Mode.isLive : Mode → Bool
  | .token => false
  | _ => true

def Mode.isRef : Mode → Bool
  | .obj .. | .persistent => true
  | _ => false

def Mode.obj? (n : Nat) (back : Option (List FVarId)) : Option Mode :=
  if n == 0 && back.isNone then none else some (.obj n false back)

structure VarInfo where
  mode : Mode
  ty : Expr
  ctor? : Option CtorInfo := none
  deriving Inhabited

def VarInfo.isPtr (i : VarInfo) : Bool :=
  i.ty == object || i.ctor?.any (·.isRef)

def VarInfo.isObj (i : VarInfo) : Bool :=
  i.ty.isPossibleRef || i.ty == ImpureType.tagged || i.ty == void

def isIgnoredTy (ty : Expr) : Bool := ty == erased

def VarInfo.isBoxed (i : VarInfo) : Bool :=
  i.mode == .nonref && i.isObj

abbrev Ctx := Std.HashMap FVarId VarInfo

abbrev M := Except String

structure Sig where
  params : Std.HashMap Name (Array (Param .impure))
  ret : Std.HashMap Name Expr

def scalarTy? (ty : Expr) : Option String :=
  if ty == uint8 then some "uint8" else if ty == uint16 then some "uint16"
  else if ty == uint32 then some "uint32" else if ty == uint64 then some "uint64"
  else if ty == usize then some "usize" else if ty == float then some "float"
  else if ty == float32 then some "float32" else none

def isObjTy (ty : Expr) : Bool := (scalarTy? ty).isNone

def litTy? : LitValue → Option String
  | .uint8 _ => some "uint8" | .uint16 _ => some "uint16" | .uint32 _ => some "uint32"
  | .uint64 _ => some "uint64" | .usize _ => some "usize"
  | .float _ => some "float" | .float32 _ => some "float32" | _ => none

def derived : Name → Option (List Nat)
  | ``Array.getInternalBorrowed => some [1]
  | ``Array.get!InternalBorrowed => some [1, 2]
  | ``Array.ugetBorrowed => some [1]
  | _ => none

def get (Γ : Ctx) (x : FVarId) : M VarInfo :=
  match Γ[x]? with
  | some i => return i
  | none => throw s!"variable {x.name} is not in scope"

def bind (Γ : Ctx) (x : FVarId) (ty : Expr) (mode : Mode) (ctor? : Option CtorInfo := none) : Ctx :=
  Γ.insert x { mode := if ty.isPossibleRef then mode else .nonref, ty, ctor? }

def live (Γ : Ctx) (x : FVarId) : M Unit := do
  unless (← get Γ x).mode.isLive do throw s!"{x.name} is not readable"

def argLive (Γ : Ctx) : Arg .impure → M Unit
  | .fvar x => live Γ x
  | _ => return ()

def argObj (Γ : Ctx) : Arg .impure → M Unit
  | .fvar x => do unless (← get Γ x).isObj do throw s!"{x.name} is not an object"
  | _ => return ()

def consumeN (Γ : Ctx) (x : FVarId) (k : Nat) : M Ctx := do
  let i ← get Γ x
  match i.mode with
  | .nonref | .persistent => return Γ
  | .obj n _ back =>
    unless k ≤ n do throw s!"cannot consume {k} references of {x.name}, which holds {n}"
    match Mode.obj? (n - k) back with
    | some m => return Γ.insert x { i with mode := m }
    | none => return Γ.erase x
  | .token => throw s!"cannot consume token {x.name}"

def consume (Γ : Ctx) (x : FVarId) : M Ctx := consumeN Γ x 1

def consumeArg (Γ : Ctx) : Arg .impure → M Ctx
  | .fvar x => consume Γ x
  | _ => return Γ

def consumeArgs (Γ : Ctx) (as : Array (Arg .impure)) : M Ctx :=
  as.foldlM consumeArg Γ

def consumeArgsWith (Γ : Ctx) (ps : Array (Param .impure)) (as : Array (Arg .impure)) : M Ctx := do
  let mut Γ := Γ
  for p in ps, a in as do
    unless p.borrow do Γ ← consumeArg Γ a
  return Γ

def borrowArgsLive (Γ : Ctx) (ps : Array (Param .impure)) (as : Array (Arg .impure)) : M Unit := do
  for p in ps, a in as do
    if p.borrow then argLive Γ a

def wf (Γ : Ctx) : M Unit := do
  for (x, i) in Γ do
    if let .obj _ _ (some ps) := i.mode then
      for p in ps do
        match Γ[p]? with
        | some j =>
          unless j.mode.isLive && !isIgnoredTy j.ty do
            throw s!"parent {p.name} of {x.name} is not readable"
        | none => throw s!"parent {p.name} of {x.name} is gone"

/--
Forget the backing of variables whose parents are gone, and drop them if they hold no references,
until the context is well-formed.
-/
partial def fixWF (Γ : Ctx) : Ctx :=
  let bad := Γ.toList.filter fun (_, i) =>
    match i.mode with
    | .obj _ _ (some ps) => ps.any fun p => !(Γ[p]?.any fun j => j.mode.isLive && !isIgnoredTy j.ty)
    | _ => false
  if bad.isEmpty then Γ else
    fixWF <| bad.foldl (init := Γ) fun Γ (x, i) =>
      match i.mode with
      | .obj (n + 1) e _ => Γ.insert x { i with mode := .obj (n + 1) e none }
      | _ => Γ.erase x

def noOwned (Γ : Ctx) : M Unit := do
  for (x, i) in Γ do
    if i.mode.isOwned then throw s!"{x.name} still holds a reference"

def refine (Γ : Ctx) (x : FVarId) (info : CtorInfo) : Ctx :=
  match Γ[x]? with
  | some i =>
    match i.mode with
    | .nonref => Γ
    | m => Γ.insert x { i with mode := if info.isRef then m else .nonref, ctor? := some info }
  | none => Γ

/-- Forget all exclusivity, as a call may change counts. -/
def unexcl (Γ : Ctx) : Ctx :=
  Γ.fold (init := Γ) fun Γ x i => match i.mode with
    | .obj n _ b => Γ.insert x { i with mode := .obj n false b }
    | _ => Γ

def argFits (Γ : Ctx) (a : Arg .impure) (ty : Expr) : M Unit := do
  match a with
  | .fvar x =>
    let i ← get Γ x
    unless isObjTy i.ty == isObjTy ty && (!isIgnoredTy i.ty || isIgnoredTy ty) do
      throw s!"{x.name} of type {i.ty} passed at type {ty}"
  | _ => unless isObjTy ty do throw s!"erased argument passed at type {ty}"

def argsFit (Γ : Ctx) (ps : Array (Param .impure)) (as : Array (Arg .impure)) : M Unit := do
  for p in ps, a in as do argFits Γ a p.type

def objTy (ty : Expr) (what : String) : M Unit := do
  unless isObjTy ty do throw s!"{what} of scalar type {ty}"

def retKind (sig : Sig) (f : Name) (ty : Expr) : M Unit := do
  let some rt := sig.ret[f]? | throw s!"no return type for {f}"
  unless isObjTy rt == isObjTy ty && (!isIgnoredTy rt || isIgnoredTy ty) do
    throw s!"result of {f} of type {rt} bound at type {ty}"

/-- `Sigs.BoxedConv`. -/
def boxedConv (sig : Sig) (f : Name) : M Unit := do
  if (derived f).isSome then throw s!"closure of {f}, which returns derived values"
  if let some ps := sig.params[f]? then
    if ps.size > 0 then
      let some rt := sig.ret[f]? | throw s!"no return type for {f}"
      unless isObjTy rt && ps.all (fun p => isObjTy p.type && !p.borrow) do
        throw s!"closure of {f}, which does not take owned objects and return an object"

def checkLet (sig : Sig) (Γ : Ctx) (decl : LetDecl .impure) : M Ctx := do
  let x := decl.fvarId
  let ty := decl.type
  match decl.value with
  | .lit l =>
    unless scalarTy? ty == litTy? l do throw s!"literal of type {ty}"
    return bind Γ x ty (.obj 1 true none)
  | .erased => objTy ty "erased value"; return bind Γ x ty (.obj 1 true none)
  | .ctor info as =>
    objTy ty "constructor"
    as.forM (argObj Γ)
    if info.isRef && info.cidx > 243 then throw "constructor tag too large"
    return bind (← consumeArgs Γ as) x ty (.obj 1 true none) (some info)
  | .oproj _ y =>
    objTy ty "projection"
    unless (← get Γ y).mode.isRef do throw s!"projection from {y.name}"
    return bind Γ x ty (.obj 0 false (some [y]))
  | .uproj _ y =>
    unless ty == usize do throw s!"uproj at type {ty}"
    unless (← get Γ y).mode.isRef do throw s!"uproj from {y.name}"
    return bind Γ x ty .nonref
  | .sproj _ _ y =>
    if isObjTy ty then throw s!"sproj at type {ty}"
    unless (← get Γ y).mode.isRef do throw s!"sproj from {y.name}"
    return bind Γ x ty .nonref
  | .unbox y =>
    if isObjTy ty then throw s!"unbox at type {ty}"
    live Γ y
    unless (← get Γ y).isObj do throw s!"unbox of {y.name}"
    return bind Γ x ty .nonref
  | .box ty' y =>
    objTy ty "box"
    if isObjTy ty' then throw s!"box of type {ty'}"
    live Γ y
    unless (← get Γ y).ty == ty' do throw s!"box of {y.name} at type {ty'}"
    return bind Γ x ty (.obj 1 true none)
  | .fap f #[] => retKind sig f ty; return bind (unexcl Γ) x ty .persistent
  | .fap f as =>
    let some ps := sig.params[f]? | throw s!"no signature for {f}"
    unless ps.size == as.size do throw s!"arity mismatch for {f}"
    retKind sig f ty
    argsFit Γ ps as
    let Γ₁ := fixWF (← consumeArgsWith Γ ps as)
    borrowArgsLive Γ₁ ps as
    let Γ₁ := unexcl Γ₁
    match derived f with
    | none => return bind Γ₁ x ty (.obj 1 false none)
    | some idxs =>
      let mut qs := []
      for i in idxs do
        if let some (.fvar q) := as[i]? then
          let j ← get Γ₁ q
          if j.mode.isRef then qs := qs ++ [q]
          else unless j.mode == .nonref && !isIgnoredTy j.ty do
            throw s!"derived result of {f} from {q.name}"
      return bind Γ₁ x ty (.obj 0 false (some qs))
  | .pap f as =>
    objTy ty "closure"
    boxedConv sig f
    as.forM (argObj Γ)
    return bind (← consumeArgs Γ as) x ty (.obj 1 true none)
  | .fvar f as =>
    objTy ty "application"
    unless (← get Γ f).isObj do throw s!"{f.name} is not an object"
    as.forM (argObj Γ)
    return bind (unexcl (fixWF (← consumeArgs (← consume Γ f) as))) x ty (.obj 1 false none)
  | .reset _ y =>
    unless ty.isPossibleRef do throw s!"reset at type {ty}"
    let i ← get Γ y
    unless i.mode matches .obj (_ + 1) .. do throw s!"reset of {y.name}, which holds no reference"
    return bind (← consume Γ y) x ty .token
  | .reuse y info _ as =>
    objTy ty "reuse"
    let i ← get Γ y
    unless i.mode matches .token do throw s!"reuse of {y.name}, which is not a token"
    unless info.isRef do throw "reuse of a constructor without fields"
    unless info.cidx ≤ 243 do throw "constructor tag too large"
    as.forM (argObj Γ)
    return bind (← consumeArgs (Γ.erase y) as) x ty (.obj 1 true none) (some info)
  | v => throw s!"unexpected let value {repr v.toExpr}"

/-- A pending join point: its parameters and the variables in scope at its definition. -/
structure Pending where
  params : Array (Param .impure)
  scope : Std.HashSet FVarId

/-- A jump to a pending join point: the context restricted to its scope, and the parents of its borrowed arguments. -/
structure Jump where
  jp : FVarId
  ctx : Ctx
  backs : Std.HashMap FVarId (List FVarId)

partial def roots (Γ : Ctx) (scope : Std.HashSet FVarId) (x : FVarId) : M (List FVarId) := do
  if scope.contains x then return [x]
  let i ← get Γ x
  match i.mode with
  | .obj _ _ (some qs) => return (← qs.mapM (roots Γ scope)).flatten
  | .persistent | .nonref => return []
  | _ => throw s!"{x.name} passed to a borrowed join point parameter is not kept alive by the join point's scope"

def dropsTo (Γ Γ' : Ctx) : M Unit := do
  for (x, i) in Γ do
    match Γ'[x]? with
    | none => if i.mode.isOwned then throw s!"{x.name} still holds a reference at a jump"
    | some i' =>
      let ok : Bool := match i.mode, i'.mode with
        | .obj n e b, .obj n' e' b' => n == n' && (!e' || e) && (b' == b || (0 < n && b'.isNone))
        | .nonref, .obj n' e' b' => i.ty.isPossibleRef && !e' && (b'.isSome || 0 < n')
        | .nonref, .persistent => i.ty.isPossibleRef
        | m, m' => m == m'
      unless ok do throw s!"{x.name} has the wrong ownership at a jump"
  for (x, _) in Γ' do
    unless Γ.contains x do throw s!"{x.name} is missing at a jump"

/-- The agreement of the contexts at all jumps: owned variables must agree, others are dropped. -/
def merge (ctxs : List Ctx) : M Ctx := do
  let some first := ctxs.head? | return {}
  let mut out : Ctx := {}
  for (x, i) in first do
    let others := ctxs.filterMap (·[x]?)
    if others.length == ctxs.length then
      -- `nonref` entries of a possible-reference type may agree with `obj` or `persistent` ones
      let rest := others.filter fun j => !(j.mode matches .nonref && j.ty.isPossibleRef)
      let rep := rest.head?.getD i
      let sameMode := (rest.isEmpty || rest.length == others.length ||
          rep.mode matches .obj .. | .persistent) &&
        rest.all fun j =>
          match rep.mode, j.mode with
          | .obj n _ _, .obj n' _ _ => n == n'
          | m, m' => m == m'
      if sameMode then
        let excl := others.all fun j => j.mode matches .obj _ true _
        let back := match rep.mode with
          | .obj _ _ b => if rest.all (fun j => match j.mode with | .obj _ _ b' => b' == b | _ => false) then b else none
          | _ => none
        let mode := match rep.mode with | .obj n _ _ => .obj n excl back | m => m
        if mode matches .obj 0 _ none then continue
        let ctor? := if others.all (fun j => j.ctor?.map (·.name) == i.ctor?.map (·.name)) then i.ctor? else none
        out := out.insert x { i with mode, ctor? }
        continue
    if others.any (·.mode.isOwned) || i.mode.isOwned then
      throw s!"{x.name} holds different references at the jumps to a join point"
  for Γ in ctxs do
    for (x, i) in Γ do
      if i.mode.isOwned && !out.contains x then
        throw s!"{x.name} holds a reference at only some jumps to a join point"
  return fixWF out

def bindParams (Γ : Ctx) (backs : Std.HashMap FVarId (List FVarId)) (ps : Array (Param .impure)) : Ctx :=
  ps.foldl (init := Γ) fun Γ p =>
    bind Γ p.fvarId p.type (if p.borrow then .obj 0 false (some (backs.getD p.fvarId [])) else .obj 1 false none)

def inPlace (J : Std.HashMap FVarId Pending) (Γ : Ctx) (x : FVarId) : M Unit := do
  unless (← get Γ x).mode matches .obj 1 true none do throw s!"in-place update of non-exclusive {x.name}"
  for (_, p) in J do
    if p.scope.contains x then throw s!"in-place update of {x.name} in scope of a pending join point"

mutual

partial def checkCode (sig : Sig) (retTy : Expr) (J : Std.HashMap FVarId Pending) (Γ : Ctx) :
    Code .impure → M (List Jump)
  | .let decl k => do
    if Γ.contains decl.fvarId then throw s!"{decl.fvarId.name} is bound twice"
    let Γ' := fixWF (← checkLet sig Γ decl)
    checkCode sig retTy J Γ' k
  | .jp decl k => do
    let scope : Std.HashSet FVarId := Γ.fold (init := {}) fun s x _ => s.insert x
    let jumpsK ← checkCode sig retTy (J.insert decl.fvarId ⟨decl.params, scope⟩) Γ k
    let mine := jumpsK.filter (·.jp == decl.fvarId)
    let others := jumpsK.filter (·.jp != decl.fvarId)
    let ctx ← if mine.isEmpty then
        pure (fixWF (Γ.filter fun _ i => !i.mode.isOwned))
      else
        merge (mine.map (·.ctx))
    let mut backs : Std.HashMap FVarId (List FVarId) := {}
    for p in decl.params do
      if p.borrow then
        let rs := (mine.flatMap fun jmp => jmp.backs.getD p.fvarId []).eraseDups
        for r in rs do
          unless ctx[r]?.any (fun i => i.mode.isRef && !(i.mode matches .obj _ true _)) do
            throw s!"parent {r.name} of borrowed join point parameter {p.fvarId.name} is not kept"
        backs := backs.insert p.fvarId rs
    for jmp in mine do
      dropsTo jmp.ctx ctx
    for (x, i) in ctx do
      let some i' := Γ[x]? | throw s!"{x.name} is in the context of join point {decl.fvarId.name} but not in scope"
      unless (i.mode matches .token) == (i'.mode matches .token) do
        throw s!"{x.name} is a token in only one of join point {decl.fvarId.name} and its scope"
    let jumpsBody ← checkCode sig retTy J (bindParams ctx backs decl.params) decl.value
    return others ++ jumpsBody
  | .jmp j as => do
    match J[j]? with
    | some p =>
      argsFit Γ p.params as
      let Γ₁ ← consumeArgsWith Γ p.params as
      let mut backs := {}
      for prm in p.params, a in as do
        if prm.borrow then
          if let .fvar x := a then
            backs := backs.insert prm.fvarId (← roots Γ₁ p.scope x)
      let mut ctx : Ctx := {}
      for (x, i) in Γ₁ do
        if p.scope.contains x then ctx := ctx.insert x i
        else if i.mode.isOwned then throw s!"{x.name} still holds a reference at a jump"
      return [{ jp := j, ctx, backs }]
    | none => throw s!"jump to unknown join point {j.name}"
  | .cases c => do
    live Γ c.discr
    if isIgnoredTy (← get Γ c.discr).ty then throw "cases on an erased value"
    let mut jumps := []
    for alt in c.alts do
      match alt with
      | .ctorAlt info k =>
        let Γ' := refine Γ c.discr info
        wf Γ'
        jumps := jumps ++ (← checkCode sig retTy J Γ' k)
      | .default k => jumps := jumps ++ (← checkCode sig retTy J Γ k)
    return jumps
  | .return x => do
    let tx := (← get Γ x).ty
    unless isObjTy tx == isObjTy retTy do
      throw s!"return of {x.name} at type {retTy}"
    noOwned (← consume Γ x)
    return []
  | .unreach _ => return []
  | .inc x n check persistent k => do
    let i ← get Γ x
    let m ← match i.mode with
      | .obj n' _ b => pure (Mode.obj (n' + n) false b)
      | .persistent => pure .persistent
      | .nonref => if i.isObj && check then pure .nonref else throw s!"inc of {x.name}"
      | _ => throw s!"inc of {x.name}"
    if persistent && !(i.mode matches .persistent | .nonref) then throw s!"persistent inc of non-persistent {x.name}"
    if !check && !i.isPtr then throw s!"unchecked inc of {x.name}, which may not be a pointer"
    unless i.isObj do throw s!"inc of {x.name}, which is not an object"
    if n == 0 then throw s!"inc of {x.name} by 0"
    checkCode sig retTy J (Γ.insert x { i with mode := m }) k
  | .dec x n check persistent objs? k => do
    let i ← get Γ x
    if persistent && !(i.mode matches .persistent | .nonref) then throw s!"persistent dec of non-persistent {x.name}"
    if !check && !i.isPtr then throw s!"unchecked dec of {x.name}, which may not be a pointer"
    unless i.mode matches .token || i.isObj do throw s!"dec of {x.name}, which is not an object"
    if let some s := objs? then
      unless i.ctor?.any (fun c => c.isRef && c.size == s) do throw s!"dec of {x.name} with wrong objs"
    let Γ₁ ← match i.mode with
      | .token =>
        if n == 1 && check && objs?.isNone then pure (Γ.erase x)
        else throw "dec of a token by more than one, unchecked, or with objs"
      | .nonref =>
        if i.isObj && check && objs?.isNone then pure Γ else throw s!"dec of {x.name}"
      | _ => consumeN Γ x n
    checkCode sig retTy J (fixWF Γ₁) k
  | .uset x _ y k => do
    unless (← get Γ y).ty == usize do throw s!"uset of {y.name}"
    live Γ y
    inPlace J Γ x
    checkCode sig retTy J Γ k
  | .sset x _ _ y ty k => do
    unless (← get Γ y).ty == ty && !isObjTy ty do throw s!"sset of {y.name}"
    live Γ y
    inPlace J Γ x
    checkCode sig retTy J Γ k
  | _ => throw "unexpected instruction"

end

def paramsCtx (ps : Array (Param .impure)) : Ctx :=
  ps.foldl (init := {}) fun Γ p =>
    bind Γ p.fvarId p.type (if p.borrow then .obj 0 false (some []) else .obj 1 false none)

def checkDecl (sig : Sig) (decl : Decl .impure) : M Unit := do
  match decl.value with
  | .code c =>
    let jumps ← checkCode sig decl.type {} (paramsCtx decl.params) c
    unless jumps.isEmpty do throw "jump to a join point outside of the declaration"
  | .extern .. => return ()

/-- All variants of `c` with one `inc` or `dec` instruction removed. -/
partial def dropOneRc : Code .impure → List (String × Code .impure)
  | .let decl k => (dropOneRc k).map fun (d, k') => (d, .let decl k')
  | .jp ⟨f, b, ps, ty, v⟩ k =>
    (dropOneRc v).map (fun (d, v') => (d, .jp ⟨f, b, ps, ty, v'⟩ k)) ++
      (dropOneRc k).map fun (d, k') => (d, .jp ⟨f, b, ps, ty, v⟩ k')
  | .cases ⟨tn, rt, d, alts⟩ =>
    (List.range alts.size).flatMap fun i =>
      match alts[i]! with
      | .ctorAlt info k => (dropOneRc k).map fun (m, k') => (m, .cases ⟨tn, rt, d, alts.set! i (.ctorAlt info k')⟩)
      | .default k => (dropOneRc k).map fun (m, k') => (m, .cases ⟨tn, rt, d, alts.set! i (.default k')⟩)
  | .inc x n chk p k =>
    (s!"inc {x.name} {n} check={chk} persistent={p}", k) :: (dropOneRc k).map fun (d, k') => (d, .inc x n chk p k')
  | .dec x n chk p o k =>
    (s!"dec {x.name} {n} check={chk} persistent={p}", k) :: (dropOneRc k).map fun (d, k') => (d, .dec x n chk p o k')
  | .uset x i y k => (dropOneRc k).map fun (d, k') => (d, .uset x i y k')
  | .sset x i o y ty k => (dropOneRc k).map fun (d, k') => (d, .sset x i o y ty k')
  | _ => []

end VerifRcCheck
