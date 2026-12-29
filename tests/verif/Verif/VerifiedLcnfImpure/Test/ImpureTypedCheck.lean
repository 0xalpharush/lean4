import Verif.VerifiedLcnfImpure.Test.Serialize
import Verif.VerifiedLcnfImpure.Test.ExpectedDiffs

/-!
An executable approximation of `Sem.Decl.ImpureTyped`, the typing of the output of `toImpure`, run on
the recorded output of `toImpure` (the input of `pushProj` occurrence 0), and of
`Sem.Decl.ImpureTypedInv`, the typing invariant of the passes before `explicitBoxing`, run on the
recorded output of `insertResetReuse`, of `simpCase`, and of `inferBorrow`, at the stages that these
passes establish. The SCCs of the expected differences of `Test/ExpectedDiffs.lean` with an incorrect
original are skipped after `inferBorrow`, since their recorded code comes from the unfixed original.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/ImpureTypedCheck.lean <dump.json>`
-/

open Lean Compiler LCNF Ser ImpureType

namespace VerifImpureTypedCheck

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

/-- The builtin signatures of `Sem.builtins`: borrow annotations and types of the parameters, and the
return type. -/
def builtinSigs : List (Name × List (Bool × Expr) × Expr) :=
  let get := [(false, erased), (true, object), (true, tobject), (false, erased)]
  let get! := [(false, erased), (true, tobject), (true, object), (true, tobject)]
  let uget := [(false, erased), (true, object), (false, usize), (false, erased)]
  let set := [(false, erased), (false, object), (true, tobject), (false, tobject), (false, erased)]
  let uset := [(false, erased), (false, object), (false, usize), (false, tobject), (false, erased)]
  let ensure := [(false, erased), (false, object)]
  [(``Array.getInternal, get, tobject), (``Array.getInternalBorrowed, get, tobject),
   (``Array.get!Internal, get!, tobject), (``Array.get!InternalBorrowed, get!, tobject),
   (``Array.uget, uget, tobject), (``Array.ugetBorrowed, uget, tobject),
   (``Array.set, set, object), (``Array.uset, uset, object),
   (``Array.ensureExclusive, ensure, object),
   (``Array.setExclusiveNoDec, set, object), (``Array.usetExclusiveNoDec, uset, object)]

def checkBuiltinSig (sig : Signature .impure) : M Unit := do
  let some (_, ps, ret) := builtinSigs.find? (·.1 == sig.name) | return ()
  unless sig.type == ret && sig.params.toList.map (fun p => (p.borrow, p.type)) == ps do
    throw s!"signature of builtin {sig.name} differs from the table"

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
    | none => false) &&
  -- `explicitBoxing` boxes a scalar parent into a fresh object.
  ((derivedArgs? v).getD []).all fun y => (K[y]?).all fun i => isObjTy i.ty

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

/--
Every `let` ends the exclusive objects, except for the object that it allocates, and a `reset` only
ends its target.
-/
def nextExcl (E : FVarIdHashSet) (x : FVarId) (v : LetValue .impure) : FVarIdHashSet :=
  match v with
  | .ctor .. | .reuse .. => ({} : FVarIdHashSet).insert x
  | .reset _ y => E.erase y
  | _ => {}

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

/-- `Sem.Code.ReadIn`: `liveIn` with the values that `sset` and `uset` store. -/
partial def readIn (jl : JL) : Code .impure → FVarIdHashSet
  | .let decl k =>
    let s := (readIn jl k).erase decl.fvarId
    (letFv decl.value).foldl (·.insert ·) s
  | .jp decl k =>
    let b := decl.params.foldl (fun s p => s.erase p.fvarId) (readIn jl decl.value)
    readIn (jl.insert decl.fvarId b) k
  | .jmp j as =>
    as.foldl (fun s a => match a with | .fvar x => s.insert x | _ => s) (jl.getD j {})
  | .cases c => c.alts.foldl (fun s alt => s.union (readIn jl alt.getCode)) (({} : FVarIdHashSet).insert c.discr)
  | .return y => ({} : FVarIdHashSet).insert y
  | .sset x _ _ y _ k | .uset x _ y k => ((readIn jl k).insert x).insert y
  | _ => {}

/-- `Sem.Code.ResetsDead`: no `reset` target is read after its `reset`. -/
partial def checkResetsDead (jl : JL) : Code .impure → M Unit
  | .let decl k => do
    if let .reset _ y := decl.value then
      if (readIn jl k).contains y then throw s!"reset target {y.name} is read after its reset"
    checkResetsDead jl k
  | .jp decl k => do
    checkResetsDead jl decl.value
    let b := decl.params.foldl (fun s p => s.erase p.fvarId) (readIn jl decl.value)
    checkResetsDead (jl.insert decl.fvarId b) k
  | .cases c => c.alts.forM (checkResetsDead jl ·.getCode)
  | .sset (k := k) .. | .uset (k := k) .. => checkResetsDead jl k
  | _ => pure ()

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

/-- The pairs of constructor names and type names of the `cases` of `c` (`Sem.Decl.CasesTyOf`). -/
partial def casesTys : Code .impure → Array (Name × Name) → Array (Name × Name)
  | .let _ k, s | .sset (k := k) .., s | .uset (k := k) .., s => casesTys k s
  | .jp decl k, s => casesTys k (casesTys decl.value s)
  | .cases c, s => c.alts.foldl (init := s) fun s alt =>
    let s := if let .ctorAlt info _ := alt then s.push (info.name, c.typeName) else s
    casesTys alt.getCode s
  | _, s => s

/-- `Sem.Code.ResetsRef`: every `reset n x` lies in an alternative `ctorAlt info` of a `cases x`, with
fields, and `n = info.size`. -/
partial def checkResets (A : List (FVarId × CtorInfo)) : Code .impure → M Unit
  | .let decl k => do
    if let .reset n x := decl.value then
      unless A.any fun (y, info) => y == x && info.isRef && n == info.size do
        throw s!"reset of {x.name} outside of a matching alternative"
    checkResets A k
  | .jp decl k => do checkResets A decl.value; checkResets A k
  | .cases c => c.alts.forM fun
    | .ctorAlt info k => checkResets ((c.discr, info) :: A) k
    | alt => checkResets A alt.getCode
  | .sset (k := k) .. | .uset (k := k) .. => checkResets A k
  | _ => return ()

/-- The `reset`s and `reuse`s of `c`. -/
partial def resetsReuses : Code .impure → Array (FVarId × Nat) × Array (FVarId × CtorInfo × Nat) →
    Array (FVarId × Nat) × Array (FVarId × CtorInfo × Nat)
  | .let decl k, (rs, us) =>
    let rs := if let .reset n _ := decl.value then rs.push (decl.fvarId, n) else rs
    let us := if let .reuse w info _ as := decl.value then us.push (w, info, as.size) else us
    resetsReuses k (rs, us)
  | .jp decl k, p => resetsReuses k (resetsReuses decl.value p)
  | .cases c, p => c.alts.foldl (fun p alt => resetsReuses alt.getCode p) p
  | .sset (k := k) .., p | .uset (k := k) .., p => resetsReuses k p
  | _, p => p

/-- `Sem.Code.ReuseSizes`. -/
def checkReuseSizes (c : Code .impure) : M Unit := do
  let (rs, us) := resetsReuses c (#[], #[])
  for (w, info, sz) in us do
    for (t, n) in rs do
      if t == w && !(sz == n && info.size == n) then
        throw s!"reuse of {w.name} with {sz} arguments and {info.size} fields for a reset of {n}"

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


structure Stage where
  casesNonempty : Bool
  borrows : Bool

def knownImpureTy (ty : Expr) : Bool :=
  ty == object || ty == tobject || ty == ImpureType.tagged || ty == void || ty == erased ||
    (scalarTy? ty).isSome

/-- `Sem.Code.ImpureTypesKnown`: every type of `c` is one of the types of impure LCNF. -/
partial def checkTypes : Code .impure → M Unit
  | .let decl k => do
    unless knownImpureTy decl.type do throw s!"unknown let type {decl.type}"
    if let .box ty .. := decl.value then
      unless knownImpureTy ty do throw s!"unknown box type {ty}"
    checkTypes k
  | .jp decl k => do
    unless knownImpureTy decl.type do throw s!"unknown join point type {decl.type}"
    for p in decl.params do
      unless knownImpureTy p.type do throw s!"unknown join point parameter type {p.type}"
    checkTypes decl.value; checkTypes k
  | .cases c => do
    unless knownImpureTy c.resultType do throw s!"unknown cases type {c.resultType}"
    c.alts.forM (checkTypes ·.getCode)
  | .unreach ty => unless knownImpureTy ty do throw s!"unknown unreach type {ty}"
  | .sset (ty := ty) (k := k) .. => do
    unless knownImpureTy ty do throw s!"unknown sset type {ty}"
    checkTypes k
  | .uset (k := k) .. | .oset (k := k) .. | .setTag (k := k) .. | .inc (k := k) .. | .dec (k := k) ..
  | .del (k := k) .. => checkTypes k
  | _ => return ()

def effTy (sig : Sig) (ty : Expr) : LetValue .impure → Expr
  | .fap f .. => sig.ret[f]?.getD ty
  | .pap .. => object
  | .uproj .. => usize
  | .erased => ImpureType.tagged
  | .lit (.nat n) => if Nat.isPossibleRef n then ty else ImpureType.tagged
  | .lit (.str ..) | .lit (.byteArray ..) => object
  | .ctor info .. => info.type
  | _ => ty

def argOk (K : KCtx) : Arg .impure → M Unit
  | .fvar x => do
    let i ← get K x
    if i.kind == .token then throw s!"token {x.name} is read"
    if isIgnoredTy i.ty then throw s!"{x.name} of type erased is passed on"
  | _ => return ()

/-- Both types are scalars, and they differ. -/
def scalarMismatch (a b : Expr) : Bool :=
  (scalarTy? a).isSome && (scalarTy? b).isSome && scalarTy? a != scalarTy? b

def argFitsIgn (K : KCtx) (a : Arg .impure) (ty : Expr) : M Unit := do
  match a with
  | .fvar x =>
    let i ← get K x
    if i.kind == .token then throw s!"token {x.name} is read"
    if isIgnoredTy i.ty && !isIgnoredTy ty then throw s!"{x.name} of type erased passed at type {ty}"
    if scalarMismatch i.ty ty then throw s!"{x.name} of type {i.ty} passed at type {ty}"
  | _ => unless isObjTy ty do throw s!"erased argument passed at type {ty}"

def argsFitIgn (K : KCtx) (ps : Array (Param .impure)) (as : Array (Arg .impure)) : M Unit := do
  for p in ps, a in as do argFitsIgn K a p.type

def projFrom? : LetValue .impure → Option FVarId
  | .oproj _ y | .uproj _ y | .sproj _ _ y => some y
  | _ => none

def checkLetValue (st : Stage) (sig : Sig) (K : KCtx) (ty : Expr) : LetValue .impure → M Unit
  | .lit l => unless scalarTy? ty == litTy? l do throw s!"literal of type {ty}"
  | .erased => return ()
  | .ctor info as => do
    as.forM (argOk K)
    if info.isRef && info.cidx > 243 then throw "tag too large"
    unless as.size == info.size do throw s!"constructor {info.name} with {as.size} arguments"
  | .oproj _ y => do unless isObjVar ty do throw s!"oproj at type {ty}"
                     isRef K y
  | .uproj _ y => isRef K y
  | .sproj _ _ y => do if isObjTy ty then throw "sproj"
                       isRef K y
  | .fap f as => do
    if borrowedName f then throw s!"call of the borrowing variant {f}"
    let some rt := sig.ret[f]? | throw s!"no return type for {f}"
    unless knownImpureTy rt do throw s!"unknown return type {rt} of {f}"
    let some ps := sig.params[f]? | throw s!"no signature for {f}"
    unless ps.size == as.size do throw s!"arity mismatch for {f}"
    argsFitIgn K ps as
    if derivable f then
      if as.isEmpty then throw s!"{f} without arguments"
      let some (Arg.fvar a) := as[if f == ``Array.get!Internal then 2 else 1]?
        | throw s!"array argument of {f} is not a variable"
      if (← get K a).kind == .nonref then throw s!"array argument {a.name} of {f} is not a pointer"
      for y in (derivedArgs? (.fap f as)).getD [] do
        let i ← get K y
        if i.kind == .nonref && isIgnoredTy i.ty then throw s!"derived argument {y.name} of ignored type"
  | .pap _ as => as.forM (argOk K)
  | .fvar f as => do
    argOk K (.fvar f)
    unless isObjTy (← get K f).ty do throw s!"applied closure {f.name} of scalar type"
    as.forM (argOk K)
  | .reset _ y => do
    unless ty == tobject do throw "reset type"
    let i ← get K y
    unless i.kind == .obj do throw s!"reset of non-object {y.name}"
    if st.borrows && i.unowned then throw s!"reset of unowned {y.name}"
  | .reuse w info _ as => do
    unless ty == object do throw s!"reuse at type {ty}"
    unless (← get K w).kind == .token do throw "reuse of non-token"
    unless info.isRef && info.cidx ≤ 243 do throw "reuse info"
    as.forM (argOk K)
  | _ => throw "unexpected let value"

mutual
partial def checkCode (st : Stage) (sig : Sig) (R : FVarIdHashSet) (retTy : Expr)
    (JK : Std.HashMap FVarId (Array (Param .impure) × FVarIdHashSet)) (K : KCtx) (E P : FVarIdHashSet) :
    Code .impure → M Unit
  | .let decl k => do
    if K.contains decl.fvarId then throw s!"{decl.fvarId.name} bound twice"
    unless knownImpureTy decl.type do throw s!"unknown type {decl.type}"
    checkLetValue st sig K decl.type decl.value
    let jl : JL := JK.fold (init := {}) fun m j (_, l) => m.insert j l
    match decl.value with
    | .reset _ y => if (liveIn jl k).contains y then throw s!"reset target {y.name} live after reset"
    | .reuse w .. => if (liveIn jl k).contains w then throw s!"token {w.name} live after reuse"
    | _ => pure ()
    let K' := bind K decl.fvarId (effTy sig decl.type decl.value) (rcKind decl.value)
      (ctorOf? decl.value) (unowned R K decl.fvarId decl.value)
    let P' := match projFrom? decl.value with | some y => P.insert y | none => P
    checkCode st sig R retTy JK K' (nextExcl E decl.fvarId decl.value) P' k
  | .jp decl k => do
    if JK.contains decl.fvarId then throw "jp bound twice"
    for p in decl.params do
      if K.contains p.fvarId then throw "param bound twice"
      unless knownImpureTy p.type do throw s!"unknown type {p.type}"
    let Kb := decl.params.foldl (fun K p => bind K p.fvarId p.type .obj none p.borrow) K
    checkCode st sig R retTy JK Kb {} P decl.value
    let jl : JL := JK.fold (init := {}) fun m j (_, l) => m.insert j l
    let b := decl.params.foldl (fun s p => s.erase p.fvarId) (liveIn jl decl.value)
    checkCode st sig R retTy (JK.insert decl.fvarId (decl.params, b)) K {} P k
  | .jmp j as => do
    let some (ps, _) := JK[j]? | throw "jump to unknown jp"
    unless ps.size == as.size do throw "jmp arity"
    argsFitIgn K ps as
    if st.borrows then
      for p in ps, a in as do
        if p.borrow then
          if let .fvar x := a then
            let i ← get K x
            unless i.kind == .nonref || i.unowned do
              throw s!"owned {x.name} passed to borrowed join point parameter {p.binderName}"
            unless isObjTy i.ty == isObjTy p.type do
              throw s!"{x.name} of type {i.ty} would be boxed for borrowed join point parameter {p.binderName}"
  | .cases c => do
    if st.casesNonempty && c.alts.isEmpty then throw "cases without alternatives"
    if c.typeName == ``lcErased then throw "cases on lcErased"
    let i ← get K c.discr
    if i.kind == .token then throw "cases on token"
    if isIgnoredTy i.ty then throw "cases on ignored"
    if scalarMismatch i.ty (mkConst c.typeName) then
      throw s!"cases on {c.discr.name} of type {i.ty} for type {c.typeName}"
    if c.alts.any (fun | .ctorAlt info _ => info.isRef | _ => false) then
      let t := mkConst c.typeName
      if (scalarTy? t).isSome || isIgnoredTy t then
        throw s!"cases with fields for type {c.typeName}"
    for alt in c.alts do
      match alt with
      | .ctorAlt info k =>
        unless i.ctor?.all (· == info) do throw s!"cases on {c.discr.name} known to be another constructor"
        if i.kind == .nonref && info.isRef then throw s!"nonref {c.discr.name} refined to {info.name}"
        if P.contains c.discr && !info.isRef then
          throw s!"projected {c.discr.name} refined to {info.name} without fields"
        let K' := if isObjTy i.ty && !isObjTy (mkConst c.typeName) then K else refine K c.discr info
        checkCode st sig R retTy JK K' {} P k
      | .default k => checkCode st sig R retTy JK K {} P k
  | .return x => argFitsIgn K (.fvar x) retTy
  | .unreach _ => return ()
  | .sset x _ _ y ty k => do
    unless E.contains x && (← get K x).kind == .obj do throw s!"sset on non-exclusive {x.name}"
    if y == x then throw s!"sset of {x.name} into itself"
    argOk K (.fvar y)
    if isObjTy ty then throw "sset type"
    if scalarMismatch (← get K y).ty ty then throw s!"sset of {y.name} at type {ty}"
    if isObjTy (← get K y).ty then throw s!"sset of {y.name} of object type {(← get K y).ty}"
    checkCode st sig R retTy JK K E P k
  | .uset x _ y k => do
    unless E.contains x && (← get K x).kind == .obj do throw s!"uset on non-exclusive {x.name}"
    if y == x then throw s!"uset of {x.name} into itself"
    argOk K (.fvar y)
    if scalarMismatch (← get K y).ty usize then throw s!"uset of {y.name}"
    if isObjTy (← get K y).ty then throw s!"uset of {y.name} of object type {(← get K y).ty}"
    checkCode st sig R retTy JK K E P k
  | _ => throw "unexpected instruction"
end

/-- The number of `reuse`s in `c`. -/
partial def reuses : Code .impure → Nat
  | .let d k => (if d.value matches .reuse .. then 1 else 0) + reuses k
  | .jp d k => reuses d.value + reuses k
  | .cases c => c.alts.foldl (fun n a => n + reuses a.getCode) 0
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => reuses k
  | _ => 0

/-- The number of calls without arguments in `c`. -/
partial def nullaryCalls : Code .impure → Nat
  | .let d k => (if d.value matches .fap _ #[] then 1 else 0) + nullaryCalls k
  | .jp d k => nullaryCalls d.value + nullaryCalls k
  | .cases c => c.alts.foldl (fun n a => n + nullaryCalls a.getCode) 0
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => nullaryCalls k
  | _ => 0

def checkDecl (st : Stage) (sig : Sig) (resets : Bool) (decl : Decl .impure) : M Unit := do
  if builtinSigs.any (·.1 == decl.name) then throw s!"declaration of builtin {decl.name}"
  for p in decl.params do
    unless knownImpureTy p.type do throw s!"unknown parameter type {p.type}"
  unless knownImpureTy decl.type do throw s!"unknown return type {decl.type}"
  match decl.value with
  | .code c =>
    let K := decl.params.foldl (fun K p => bind K p.fvarId p.type .obj none p.borrow) {}
    checkCode st sig (resetTargets c {}) decl.type {} K {} {} c
    checkTypes c
    if resets then checkResets [] c
    checkResetsDead {} c
    checkReuseSizes c
    checkNoProjectedClosure c
  | .extern .. => return ()

/-! ## `Sem.Decl.ImpureTyped` -/

namespace Input

abbrev TCtx := Std.HashMap FVarId Expr

/-- `Sem.TyStrictlyCompatible`. -/
def strict (s t : Expr) : Bool :=
  s == t
    || (s == tobject && (t == object || t == ImpureType.tagged || t == void || t == erased))
    || (t == tobject && (s == object || s == ImpureType.tagged || s == void || s == erased))
    || (s == erased && t == void) || (s == void && t == erased)

/-- `Sem.TyBoxingCompatible`. -/
def boxing (s t : Expr) : Bool :=
  strict s t || ((scalarTy? s).isSome && strict s.boxed t)
    || ((scalarTy? t).isSome && (s == tobject
      || (s == ImpureType.tagged && t.boxed == ImpureType.tagged)
      || (s == object && t.boxed == object)))

def get (K : TCtx) (x : FVarId) : M Expr :=
  match K[x]? with
  | some ty => return ty
  | none => throw s!"variable {x.name} is not in scope"

def argFits (K : TCtx) (a : Arg .impure) (ty : Expr) : M Unit := do
  match a with
  | .fvar x =>
    let xty ← get K x
    unless boxing xty ty do throw s!"{x.name} of type {xty} passed at type {ty}"
    if ty == object && !xty.isPossibleRef then throw s!"non-pointer {x.name} passed at type {ty}"
  | _ => unless strict erased ty do throw s!"erased argument passed at type {ty}"

def argsFit (K : TCtx) (ps : Array (Param .impure)) (as : Array (Arg .impure)) : M Unit := do
  unless ps.size == as.size do throw s!"{as.size} arguments for {ps.size} parameters"
  for p in ps, a in as do argFits K a p.type

def argStorable (K : TCtx) (a : Arg .impure) : M Unit := do
  argFits K a tobject
  if let .fvar x := a then
    if (← get K x) == erased then throw s!"{x.name} of type erased is stored"

def refine (K : TCtx) (x : FVarId) (info : CtorInfo) : TCtx :=
  if info.isRef then K.insert x object
  else match K[x]? with
    | some ty => if ty.isPossibleRef then K.insert x ImpureType.tagged else K
    | none => K

def isPossibleRef (K : TCtx) (x : FVarId) : M Unit := do
  unless (← get K x).isPossibleRef do throw s!"{x.name} is not a possible pointer"

def litTy : LitValue → Expr
  | .uint8 _ => uint8 | .uint16 _ => uint16 | .uint32 _ => uint32 | .uint64 _ => uint64
  | .usize _ => usize | .float _ => float | .float32 _ => float32
  | .nat n => if Nat.isPossibleRef n then tobject else ImpureType.tagged
  | .str _ | .byteArray _ => object

def checkLetValue (sig : Sig) (K : TCtx) (ty : Expr) : LetValue .impure → M Unit
  | .lit l => unless ty == litTy l do throw s!"literal at type {ty}"
  | .erased => unless ty == erased || ty == void do throw s!"erased value at type {ty}"
  | .ctor info as => do
    unless as.size == info.size do throw s!"constructor {info.name} with {as.size} arguments"
    as.forM (argStorable K)
    if info.isRef && info.cidx > 243 then throw "tag too large"
    unless ty == info.type do throw s!"constructor {info.name} at type {ty}"
  | .oproj _ y => do
    unless ty == object || ty == tobject || ty == ImpureType.tagged do
      throw s!"oproj at type {ty}"
    isPossibleRef K y
  | .uproj _ y => do
    unless ty == usize do throw s!"uproj at type {ty}"
    isPossibleRef K y
  | .sproj _ _ y => do
    unless (scalarTy? ty).isSome do throw s!"sproj at type {ty}"
    isPossibleRef K y
  | .fap f as => do
    -- This is `noBorrowedCalls` of `Sem.ToImpureDeclsOk`.
    if borrowedName f then throw s!"input calls {f}"
    let some rt := sig.ret[f]? | throw s!"no return type for {f}"
    let some ps := sig.params[f]? | throw s!"no signature for {f}"
    unless boxing rt ty do throw s!"result of {f} of type {rt} at type {ty}"
    argsFit K ps as
  | .pap f as => do
    let some ps := sig.params[f]? | throw s!"no signature for {f}"
    unless as.size < ps.size do throw s!"pap of {f} with {as.size} of {ps.size} arguments"
    as.forM (argStorable K)
    unless ty == object do throw s!"pap at type {ty}"
  | .fvar f as => do
    unless (← get K f).isPossibleRef do throw s!"applied closure {f.name} is not a possible pointer"
    as.forM (argStorable K)
  | _ => throw "unexpected let value"

partial def checkCode (sig : Sig) (retTy : Expr) (JK : Std.HashMap FVarId (Array (Param .impure)))
    (K : TCtx) (E : Option FVarId) : Code .impure → M Unit
  | .let decl k => do
    if K.contains decl.fvarId then throw s!"{decl.fvarId.name} bound twice"
    unless knownImpureTy decl.type do throw s!"unknown type {decl.type}"
    checkLetValue sig K decl.type decl.value
    let E' := if decl.value matches .ctor .. then some decl.fvarId else none
    let boundTy := match decl.value with
      | .fap f .. => sig.ret[f]?.getD decl.type
      | _ => decl.type
    checkCode sig retTy JK (K.insert decl.fvarId boundTy) E' k
  | .jp decl k => do
    if JK.contains decl.fvarId then throw "jp bound twice"
    for p in decl.params do
      if K.contains p.fvarId then throw "param bound twice"
      unless knownImpureTy p.type do throw s!"unknown type {p.type}"
    let ids := decl.params.toList.map (·.fvarId)
    unless ids.eraseDups.length == ids.length do throw "jp parameters not distinct"
    unless knownImpureTy decl.type do throw s!"unknown join point type {decl.type}"
    let Kb := decl.params.foldl (fun K p => K.insert p.fvarId p.type) K
    checkCode sig retTy JK Kb none decl.value
    checkCode sig retTy (JK.insert decl.fvarId decl.params) K none k
  | .jmp j as => do
    let some ps := JK[j]? | throw "jump to unknown jp"
    argsFit K ps as
  | .return x => argFits K (.fvar x) retTy
  | .unreach ty => unless knownImpureTy ty do throw s!"unknown unreach type {ty}"
  | .cases c => do
    unless knownImpureTy c.resultType do throw s!"unknown cases type {c.resultType}"
    let tn := mkConst c.typeName
    unless tn.isPossibleRef || (scalarTy? tn).isSome do throw s!"cases on type {c.typeName}"
    let dty ← get K c.discr
    if dty == erased || dty == void then throw s!"cases on {c.discr.name} of type {dty}"
    unless boxing dty tn do throw s!"cases on {c.discr.name} of type {dty} for type {c.typeName}"
    if (scalarTy? dty).isSome && dty != tn then
      throw s!"cases on scalar {c.discr.name} of type {dty} for type {c.typeName}"
    for alt in c.alts do
      match alt with
      | .ctorAlt info k =>
        if info.isRef && !(tn == object || tn == tobject) then
          throw s!"cases with fields for type {c.typeName}"
        checkCode sig retTy JK (refine K c.discr info) none k
      | .default k => checkCode sig retTy JK K none k
  | .sset x _ _ y ty k => do
    unless E == some x do throw s!"sset on non-fresh {x.name}"
    if y == x then throw s!"sset of {x.name} into itself"
    isPossibleRef K x
    unless (scalarTy? ty).isSome do throw s!"sset at type {ty}"
    let yty ← get K y
    unless boxing yty ty do throw s!"sset of {y.name} of type {yty} at type {ty}"
    checkCode sig retTy JK K E k
  | .uset x _ y k => do
    unless E == some x do throw s!"uset on non-fresh {x.name}"
    if y == x then throw s!"uset of {x.name} into itself"
    isPossibleRef K x
    let yty ← get K y
    unless boxing yty usize do throw s!"uset of {y.name} of type {yty}"
    checkCode sig retTy JK K E k
  | _ => throw "unexpected instruction"

def checkDecl (sig : Sig) (decl : Decl .impure) : M Unit := do
  if builtinSigs.any (·.1 == decl.name) then throw s!"declaration of builtin {decl.name}"
  for p in decl.params do
    unless knownImpureTy p.type do throw s!"unknown parameter type {p.type}"
  unless knownImpureTy decl.type do throw s!"unknown return type {decl.type}"
  if let .code c := decl.value then
    let K := decl.params.foldl (fun K p => K.insert p.fvarId p.type) {}
    checkCode sig decl.type {} K none c

end Input

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: ImpureTypedCheck <dump.json>"; return 2
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let mut checked : Std.HashMap String Nat := {}
  let mut nullary : Std.HashMap String Nat := {}
  let mut reuseCount : Std.HashMap String Nat := {}
  let mut skipped := 0
  let mut failures := 0
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    let occurrence ← liftDec <| getNat (← liftDec <| field inv "occurrence")
    -- `none` stands for the `toImpure` output, checked against `Sem.Decl.ImpureTyped`.
    let some (what, st?, fld, sigFld) :=
        if name == `pushProj && occurrence == 0 then some ("toImpure output", none, "input", "sigs")
        else if name == `resetReuse then some ("insertResetReuse output", some (Stage.mk false false), "output", "outSigs")
        else if name == `simpCase then some ("simpCase output", some (Stage.mk true false), "output", "outSigs")
        else if name == `inferBorrow then some ("inferBorrow output", some (Stage.mk true true), "output", "outSigs")
        else none
      | continue
    let decls ← liftDec <| decDecls (← liftDec <| field inv fld)
    if st?.any (·.borrows) && VerifExpectedDiffs.touchesExpectedDiff decls then
      skipped := skipped + 1
      continue
    let sigs ← liftDec <| (← liftDec <| getArr sigFld (← liftDec <| field inv sigFld)).mapM decSignature
    for sig in sigs do
      if let .error e := checkBuiltinSig sig then
        failures := failures + 1
        IO.eprintln s!"IMPURETYPED FAILS ({what}): {e}"
    let mut tyOf : Std.HashMap Name Name := {}
    for decl in decls do
      if let .code c := decl.value then
        for (ctor, tn) in casesTys c #[] do
          if let some tn' := tyOf[ctor]? then
            if tn != tn' then
              failures := failures + 1
              IO.eprintln s!"IMPURETYPED FAILS ({what}): cases on {ctor} with types {tn} and {tn'}"
          else tyOf := tyOf.insert ctor tn
    let params := sigs.foldl (fun m s => m.insert s.name s.params) {}
    let ret := sigs.foldl (fun m s => m.insert s.name s.type) {}
    for decl in decls do
      checked := checked.alter what (some <| ·.getD 0 + 1)
      if let .code c := decl.value then
        nullary := nullary.alter what (some <| ·.getD 0 + nullaryCalls c)
        reuseCount := reuseCount.alter what (some <| ·.getD 0 + reuses c)
      let res := match st? with
        | some st => checkDecl st { params, ret } (name == `resetReuse) decl
        | none => Input.checkDecl { params, ret } decl
      match res with
      | .ok () => pure ()
      | .error e =>
        failures := failures + 1
        IO.eprintln s!"IMPURETYPED FAILS for {decl.name} ({what}): {e}"
      -- On the `toImpure` output this is `noProjectedClosure` of `Sem.ToImpureDeclsOk`.
      if let (none, .code c) := (st?, decl.value) then
        if let .error e := checkNoProjectedClosure c then
          failures := failures + 1
          IO.eprintln s!"IMPURETYPED FAILS for {decl.name} ({what}): {e}"
  for (what, n) in checked.toList do
    let judgment := if what == "toImpure output" then "ImpureTyped" else "ImpureTypedInv"
    IO.println s!"{n} declarations of the {what} checked against {judgment}"
  for (what, n) in nullary.toList do
    IO.println s!"{n} calls without arguments in the {what} checked for their arity"
  for (what, n) in reuseCount.toList do
    IO.println s!"{n} reuses in the {what} checked for the type object"
  IO.println s!"{skipped} invocations skipped as expected differences, {failures} fail"
  return if failures == 0 then 0 else 1

end VerifImpureTypedCheck

def main (args : List String) : IO UInt32 := VerifImpureTypedCheck.main args
