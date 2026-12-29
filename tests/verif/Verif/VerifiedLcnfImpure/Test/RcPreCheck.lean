import Verif.VerifiedLcnfImpure.Test.Serialize
import Verif.VerifiedLcnfImpure.Test.ExpectedDiffs
import Verif.VerifiedLcnfImpure.Passes.PushProj
import Verif.VerifiedLcnfImpure.Passes.ResetReuse
import Verif.VerifiedLcnfImpure.Passes.ElimDead
import Verif.VerifiedLcnfImpure.Passes.SimpCase
import Verif.VerifiedLcnfImpure.Passes.InferBorrow
import Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing

/-!
An executable approximation of the precondition `Sem.Decl.RcPre` of `explicitRc`, run on the inputs
of `explicitRc` recorded by `Test/Dump.lean`. It is only a test of the precondition against the code
that reaches `explicitRc`, and not verified. For the SCCs of the expected differences of
`Test/ExpectedDiffs.lean` with an incorrect original, the recorded inputs come from the unfixed
original, so the translated passes are run instead, from the recorded input of `pushProj` up to
`explicitBoxing`.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/RcPreCheck.lean <dump.json>`
-/

open Lean Compiler LCNF Ser ImpureType

namespace VerifRcPreCheck

inductive Kind where
  | nonref | obj | persistent | token
  deriving BEq, Inhabited

structure KInfo where
  kind : Kind
  ty : Expr
  ctor? : Option CtorInfo := none
  unowned : Bool := false
  deriving Inhabited

abbrev KCtx := Std.HashMap FVarId KInfo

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
def isIgnoredTy (ty : Expr) : Bool := ty == erased
def isObjVar (ty : Expr) : Bool := ty.isPossibleRef || ty == ImpureType.tagged || ty == void

def litTy? : LitValue → Option String
  | .uint8 _ => some "uint8" | .uint16 _ => some "uint16" | .uint32 _ => some "uint32"
  | .uint64 _ => some "uint64" | .usize _ => some "usize"
  | .float _ => some "float" | .float32 _ => some "float32" | _ => none

def derivable (f : Name) : Bool :=
  f == ``Array.getInternal || f == ``Array.get!Internal || f == ``Array.uget

def borrowedName (f : Name) : Bool :=
  f == ``Array.getInternalBorrowed || f == ``Array.get!InternalBorrowed || f == ``Array.ugetBorrowed

def get (K : KCtx) (x : FVarId) : M KInfo :=
  match K[x]? with
  | some i => return i
  | none => throw s!"variable {x.name} is not in scope"

def bind (K : KCtx) (x : FVarId) (ty : Expr) (kind : Kind) (ctor? : Option CtorInfo) (unowned : Bool) :
    KCtx :=
  K.insert x { kind := if ty.isPossibleRef then kind else .nonref, ty, ctor?, unowned }

def refine (K : KCtx) (x : FVarId) (info : CtorInfo) : KCtx :=
  match K[x]? with
  | some i =>
    match i.kind with
    | .nonref => K
    | k => K.insert x { i with kind := if info.isRef then k else .nonref, ctor? := some info }
  | none => K

def isRef (K : KCtx) (x : FVarId) : M Unit := do
  let i ← get K x
  unless i.kind == .obj || i.kind == .persistent do throw s!"{x.name} is not a reference"

def live (K : KCtx) : Arg .impure → M Unit
  | .fvar x => do if (← get K x).kind == .token then throw s!"token {x.name} is read"
  | _ => return ()

def argObj (K : KCtx) (a : Arg .impure) : M Unit := do
  live K a
  if let .fvar x := a then
    unless isObjVar (← get K x).ty do throw s!"{x.name} is not an object"

def argsFit (K : KCtx) (ps : Array (Param .impure)) (as : Array (Arg .impure)) : M Unit := do
  for p in ps, a in as do
    live K a
    match a with
    | .fvar x =>
      let i ← get K x
      unless isObjTy i.ty == isObjTy p.type && (!isIgnoredTy i.ty || isIgnoredTy p.type) do
        throw s!"{x.name} of type {i.ty} passed at type {p.type}"
    | _ => unless isObjTy p.type do throw s!"erased argument passed at type {p.type}"

def derivedArgs? : LetValue .impure → Option (List FVarId)
  | .oproj _ y => some [y]
  | .fap ``Array.getInternal args => if let .fvar y := args[1]! then some [y] else none
  | .fap ``Array.get!Internal args =>
    some ([args[1]!, args[2]!].filterMap fun | .fvar y => some y | _ => none)
  | .fap ``Array.uget args => if let .fvar y := args[1]! then some [y] else none
  | _ => none

def refParents (K : KCtx) (ys : List FVarId) : List FVarId :=
  ys.filter fun y => (K[y]?).any (·.kind != .nonref)

def unowned (R : FVarIdHashSet) (K : KCtx) (x : FVarId) (v : LetValue .impure) : Bool :=
  (match v with | .fap _ #[] => true | _ => false) ||
  (!R.contains x && match derivedArgs? v with
    | some ys => let ps := refParents K ys; !ps.isEmpty && ps.all fun y => (K[y]?).any (·.unowned)
    | none => false)

def rcKind : LetValue .impure → Kind
  | .reset .. => .token
  | .fap _ #[] => .persistent
  | _ => .obj

def ctorOf? : LetValue .impure → Option CtorInfo
  | .ctor info _ => some info
  | _ => none

def letFv : LetValue .impure → List FVarId
  | .fvar f as => f :: as.toList.filterMap (fun | .fvar x => some x | _ => none)
  | .ctor _ as | .fap _ as | .pap _ as => as.toList.filterMap (fun | .fvar x => some x | _ => none)
  | .oproj _ y | .uproj _ y | .sproj _ _ y | .reset _ y | .box _ y | .unbox y | .isShared y => [y]
  | .reuse y _ _ as => y :: as.toList.filterMap (fun | .fvar x => some x | _ => none)
  | _ => []

def isCall : LetValue .impure → Bool
  | .fap .. | .fvar .. => true
  | _ => false

def nextExcl (E : FVarIdHashSet) (x : FVarId) (v : LetValue .impure) : FVarIdHashSet :=
  let E := if isCall v then {} else (letFv v).foldl (·.erase ·) E
  match v with
  | .ctor .. | .reuse .. => E.insert x
  | _ => E

abbrev JL := Std.HashMap FVarId FVarIdHashSet

mutual
partial def liveIn (jl : JL) : Code .impure → FVarIdHashSet
  | .let decl k =>
    let s := (liveIn jl k).erase decl.fvarId
    (letFv decl.value).foldl (·.insert ·) s
  | .jp decl k =>
    let b := decl.params.foldl (fun s p => s.erase p.fvarId) (liveIn jl decl.value)
    liveIn (jl.insert decl.fvarId b) k
  | .jmp j as =>
    as.foldl (fun s a => match a with | .fvar x => s.insert x | _ => s) (jl.getD j {})
  | .cases c => c.alts.foldl (fun s alt => s.union (liveIn jl alt.getCode)) (({} : FVarIdHashSet).insert c.discr)
  | .return y => ({} : FVarIdHashSet).insert y
  | .sset x _ _ _ _ k | .uset x _ _ k => (liveIn jl k).insert x
  | _ => {}
end

partial def jumpsTo (j : FVarId) : Code .impure → Bool
  | .let _ k | .sset (k := k) .. | .uset (k := k) .. => jumpsTo j k
  | .jp decl k => jumpsTo j decl.value || jumpsTo j k
  | .cases c => c.alts.any (jumpsTo j ·.getCode)
  | .jmp j' _ => j == j'
  | _ => false

partial def resetTargets : Code .impure → FVarIdHashSet → FVarIdHashSet
  | .let decl k, s => resetTargets k (if let .reset _ y := decl.value then s.insert y else s)
  | .jp decl k, s => resetTargets k (resetTargets decl.value s)
  | .cases c, s => c.alts.foldl (fun s alt => resetTargets alt.getCode s) s
  | .sset (k := k) .., s | .uset (k := k) .., s => resetTargets k s
  | _, s => s

partial def collectLets : Code .impure → Array (LetValue .impure) → Array (LetValue .impure)
  | .let decl k, s => collectLets k (s.push decl.value)
  | .jp decl k, s => collectLets k (collectLets decl.value s)
  | .cases c, s => c.alts.foldl (fun s alt => collectLets alt.getCode s) s
  | .sset (k := k) .., s | .uset (k := k) .., s => collectLets k s
  | _, s => s

def checkNoProjectedClosure (c : Code .impure) : M Unit := do
  let vs := collectLets c #[]
  let mut projected : FVarIdHashSet := {}
  for v in vs do
    for y in (derivedArgs? v).getD [] do projected := projected.insert y
    match v with
    | .uproj _ y | .sproj _ _ y => projected := projected.insert y
    | _ => pure ()
  for v in vs do
    if let .fvar f _ := v then
      if projected.contains f then throw s!"applied closure {f.name} is projected from"

structure JInfo where
  params : Array (Param .impure)

/-- `Sigs.BoxedConv`. -/
def boxedConv (sig : Sig) (f : Name) : M Unit := do
  if borrowedName f then throw s!"closure of {f}, which returns derived values"
  if let some ps := sig.params[f]? then
    if ps.size > 0 then
      let some rt := sig.ret[f]? | throw s!"no return type for {f}"
      unless isObjTy rt && ps.all (fun p => isObjTy p.type && !p.borrow) do
        throw s!"closure of {f}, which does not take owned objects and return an object"

def checkLetValue (sig : Sig) (K : KCtx) (ty : Expr) : LetValue .impure → M Unit
  | .lit l => unless scalarTy? ty == litTy? l do throw s!"literal of type {ty}"
  | .erased => unless isObjTy ty do throw "erased of scalar type"
  | .ctor info as => do
    unless isObjTy ty do throw "ctor of scalar type"
    as.forM (argObj K)
    if info.isRef && info.cidx > 243 then throw "tag too large"
    if !info.isRef && ty.isPossibleRef then throw s!"constructor without fields at type {ty}"
  | .oproj _ y => do unless isObjVar ty do throw s!"oproj at type {ty}"
                     isRef K y
  | .uproj _ y => do unless ty == usize do throw "uproj"
                     isRef K y
  | .sproj _ _ y => do if isObjTy ty then throw "sproj"
                       isRef K y
  | .unbox y => do
    if isObjTy ty then throw "unbox"
    argObj K (.fvar y)
  | .box ty' y => do
    unless isObjTy ty do throw "box"
    if isObjTy ty' then throw "box of object"
    live K (.fvar y)
    unless (← get K y).ty == ty' do throw "box type"
  | .fap f as => do
    if borrowedName f then throw s!"input calls {f}"
    let some rt := sig.ret[f]? | throw s!"no return type for {f}"
    unless isObjTy rt == isObjTy ty && (!isIgnoredTy rt || isIgnoredTy ty) do
      throw s!"result of {f} of type {rt} bound at type {ty}"
    if as.isEmpty then
      if derivable f then throw s!"{f} without arguments"
    else
      let some ps := sig.params[f]? | throw s!"no signature for {f}"
      unless ps.size == as.size do throw s!"arity mismatch for {f}"
      argsFit K ps as
      if derivable f then
        for y in (derivedArgs? (.fap f as)).getD [] do
          let i ← get K y
          if i.kind == .nonref && isIgnoredTy i.ty then throw s!"derived argument {y.name} of ignored type"
  | .pap f as => do
    unless isObjTy ty do throw "pap"
    boxedConv sig f
    as.forM (argObj K)
  | .fvar f as => do
    unless isObjTy ty do throw "ap"
    argObj K (.fvar f)
    as.forM (argObj K)
  | .reset _ y => do
    unless ty == tobject do throw "reset type"
    let i ← get K y
    unless i.kind == .obj do throw s!"reset of non-object {y.name}"
    if i.unowned then throw s!"reset of unowned {y.name}"
  | .reuse w info _ as => do
    unless isObjTy ty do throw "reuse"
    unless (← get K w).kind == .token do throw "reuse of non-token"
    unless info.isRef && info.cidx ≤ 243 do throw "reuse info"
    as.forM (argObj K)
  | _ => throw "unexpected let value"

mutual
partial def checkCode (sig : Sig) (R : FVarIdHashSet) (retTy : Expr)
    (JK : Std.HashMap FVarId (Array (Param .impure) × FVarIdHashSet)) (K : KCtx) (E : FVarIdHashSet) :
    Code .impure → M Unit
  | .let decl k => do
    if K.contains decl.fvarId then throw s!"{decl.fvarId.name} bound twice"
    checkLetValue sig K decl.type decl.value
    let jl : JL := JK.fold (init := {}) fun m j (_, l) => m.insert j l
    match decl.value with
    | .reset _ y => if (liveIn jl k).contains y then throw s!"reset target {y.name} live after reset"
    | .reuse w .. => if (liveIn jl k).contains w then throw s!"token {w.name} live after reuse"
    | _ => pure ()
    let K' := bind K decl.fvarId decl.type (rcKind decl.value) (ctorOf? decl.value)
      (unowned R K decl.fvarId decl.value)
    checkCode sig R retTy JK K' (nextExcl E decl.fvarId decl.value) k
  | .jp decl k => do
    if JK.contains decl.fvarId then throw "jp bound twice"
    for p in decl.params do if K.contains p.fvarId then throw "param bound twice"
    unless jumpsTo decl.fvarId k do throw s!"dead join point {decl.fvarId.name}"
    let Kb := decl.params.foldl (fun K p => bind K p.fvarId p.type .obj none p.borrow) K
    checkCode sig R retTy JK Kb {} decl.value
    let jl : JL := JK.fold (init := {}) fun m j (_, l) => m.insert j l
    let b := decl.params.foldl (fun s p => s.erase p.fvarId) (liveIn jl decl.value)
    checkCode sig R retTy (JK.insert decl.fvarId (decl.params, b)) K {} k
  | .jmp j as => do
    let some (ps, _) := JK[j]? | throw "jump to unknown jp"
    unless ps.size == as.size do throw "jmp arity"
    argsFit K ps as
    for p in ps, a in as do
      if p.borrow then
        if let .fvar x := a then
          let i ← get K x
          unless i.kind == .nonref || i.unowned do
            throw s!"owned {x.name} passed to borrowed join point parameter {p.binderName}"
  | .cases c => do
    if c.alts.isEmpty then throw "cases without alternatives"
    let i ← get K c.discr
    if i.kind == .token then throw "cases on token"
    if isIgnoredTy i.ty then throw "cases on ignored"
    for alt in c.alts do
      match alt with
      | .ctorAlt info k =>
        unless i.ctor?.all (· == info) do throw s!"cases on {c.discr.name} known to be another constructor"
        if i.kind == .nonref && info.isRef then throw s!"nonref {c.discr.name} refined to {info.name}"
        checkCode sig R retTy JK (refine K c.discr info) E k
      | .default k => checkCode sig R retTy JK K E k
  | .return x => do
    let i ← get K x
    if i.kind == .token then throw "return token"
    unless isObjTy i.ty == isObjTy retTy do
      throw "return type"
  | .unreach _ => return ()
  | .sset x _ _ y ty k => do
    unless E.contains x && (← get K x).kind == .obj do throw s!"sset on non-exclusive {x.name}"
    live K (.fvar y)
    unless (← get K y).ty == ty && !isObjTy ty do throw "sset type"
    checkCode sig R retTy JK K E k
  | .uset x _ y k => do
    unless E.contains x && (← get K x).kind == .obj do throw s!"uset on non-exclusive {x.name}"
    live K (.fvar y)
    unless (← get K y).ty == usize do throw "uset type"
    checkCode sig R retTy JK K E k
  | _ => throw "unexpected instruction"
end

def checkDecl (sig : Sig) (decl : Decl .impure) : M Unit := do
  match decl.value with
  | .code c =>
    let K := decl.params.foldl (fun K p => bind K p.fvarId p.type .obj none p.borrow) {}
    checkCode sig (resetTargets c {}) decl.type {} K {} c
    checkNoProjectedClosure c
  | .extern .. => return ()

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def mkLCtx (decls : Array (Decl .impure)) : LCtx :=
  let b := Binders.ofDecls decls
  let lctx := b.params.foldl (·.addParam ·) {}
  let lctx := b.letDecls.foldl (·.addLetDecl ·) lctx
  b.funDecls.foldl (·.addFunDecl ·) lctx

/-- Runs the translated passes up to `explicitBoxing` on the recorded invocation `inv` of `pushProj`. -/
def replay (env : Environment) (inv : Json) : IO (Array (Decl .impure) × Sig) := do
  let input ← liftDec <| decDecls (← liftDec <| field inv "input")
  let ngen ← liftDec <| decNameGenerator (← liftDec <| field inv "ngen")
  let nextIdx ← liftDec <| getNat (← liftDec <| field inv "nextIdx")
  let sigs ← liftDec <| (← liftDec <| getArr "sigs" (← liftDec <| field inv "sigs")).mapM decSignature
  let exports ← liftDec <| (← liftDec <| getArr "exports" (← liftDec <| field inv "exports")).mapM decName
  let env ← IO.ofExcept <| exports.foldlM (init := env) fun env n => exportAttr.setParam env n n
  let externs ← liftDec <| (← liftDec <| getArr "externs" (← liftDec <| field inv "externs")).mapM
    fun j => return (← decName (← field j "name"),
      { entries := (← (← getArr "entries" (← field j "entries")).mapM decExternEntry).toList : ExternAttrData })
  let env ← IO.ofExcept <| externs.foldlM (init := env) fun env (n, d) => externAttr.setParam env n d
  let auxDeclCache ← liftDec <| (← liftDec <| getArr "auxDeclCache" (← liftDec <| field inv "auxDeclCache")).mapM
    fun e => return ((⟨.impure, ← decDecl (← field e "decl")⟩ : AuxDeclCacheKey), ← decName (← field e "name"))
  let s : CompilerM.State := {
    lctx := mkLCtx input
    nextIdx
    ngen
    env
    impureSigs := sigs.foldl (fun m sig => m.insert sig.name sig) {}
    auxDeclCache := auxDeclCache.toList
  }
  let x : CompilerM (Array (Decl .impure)) := do
    let decls ← (pushProj (occurrence := 0)).run input
    let decls ← insertResetReuse.run decls
    let decls ← (elimDeadVars (phase := .impure) (occurrence := 0)).run decls
    let decls ← simpCase.run decls
    let decls ← inferBorrow.run decls
    explicitBoxing.run decls
  match (x { phase := .impure, config := {} }).run s with
  | .error e => throw <| IO.userError s!"translated passes failed: {← e.toMessageData.toString}"
  | .ok (out, s') =>
    let sigs := s'.impureSigs.toList.map (·.2)
    return (out, { params := sigs.foldl (fun m s => m.insert s.name s.params) {},
                   ret := sigs.foldl (fun m s => m.insert s.name s.type) {} })

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: RcPreCheck <dump.json>"; return 2
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let mut checked := 0
  let mut replayed := 0
  let mut failures := 0
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    let input ← liftDec <| decDecls (← liftDec <| field inv "input")
    if VerifExpectedDiffs.touchesExpectedDiff input then
      if name == `pushProj && (← liftDec <| getNat (← liftDec <| field inv "occurrence")) == 0 then
        let (out, sig) ← replay (← mkEmptyEnvironment) inv
        for decl in out do
          replayed := replayed + 1
          match checkDecl sig decl with
          | .ok () => pure ()
          | .error e =>
            failures := failures + 1
            IO.eprintln s!"PRECONDITION FAILS for {decl.name} (translated passes): {e}"
      continue
    unless name == `explicitRc do continue
    let sigs ← liftDec <| (← liftDec <| getArr "sigs" (← liftDec <| field inv "sigs")).mapM decSignature
    let params := sigs.foldl (fun m s => m.insert s.name s.params) {}
    let ret := sigs.foldl (fun m s => m.insert s.name s.type) {}
    for decl in input do
      checked := checked + 1
      match checkDecl { params, ret } decl with
      | .ok () => pure ()
      | .error e =>
        failures := failures + 1
        IO.eprintln s!"PRECONDITION FAILS for {decl.name}: {e}"
  IO.println s!"{checked} recorded and {replayed} replayed inputs of explicitRc checked against its precondition, {failures} fail"
  return if failures == 0 then 0 else 1

end VerifRcPreCheck

def main (args : List String) : IO UInt32 := VerifRcPreCheck.main args
