module

public import Verif.VerifiedLcnfImpure.Base.LCtx
public import Lean.Compiler.LCNF.ConfigOptions
import all Lean.Compiler.LCNF.Basic

/-!
A `StateT`-based replacement for `Lean.Compiler.LCNF.CompilerM` with the same names, so that pass
code can be translated verbatim. The effects of `CoreM` that the passes rely on (fresh names, the
environment, and the impure declaration store written by `saveImpure`) are part of the state.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

inductive Phase where
  | base
  | mono
  | impure
  deriving Inhabited, DecidableEq

@[reducible] def Phase.toPurity : Phase → Purity
  | .base | .mono => .pure
  | .impure => .impure

structure  AuxDeclCacheKey where
  pu : Purity
  decl : Decl pu
  deriving BEq

structure CompilerM.State where
  lctx     : LCtx := {}
  nextIdx : Nat := 1
  ngen : NameGenerator := {}
  env : Environment
  impureSigs : Std.HashMap Name (Signature .impure) := {}
  impureDecls : Std.HashMap Name (Decl .impure) := {}
  /--
  The state of the environment extension `auxDeclCacheExt` of `Lean.Compiler.LCNF.AuxDeclCache`,
  newest entry first.
  -/
  auxDeclCache : List (AuxDeclCacheKey × Name) := []

structure CompilerM.Context where
  phase : Phase
  config : ConfigOptions
  deriving Inhabited

abbrev CompilerM := ReaderT CompilerM.Context <| StateT CompilerM.State <| Except Exception

/--
`try ... finally` in `CompilerM`, for `CoreM` code that uses it. The finalizer runs after the body
returns; an exception aborts the computation and discards the state anyway.
-/
instance : MonadFinally (Except ε) where
  tryFinally' x h := match x with
    | .ok a => do return (a, ← h (some a))
    | .error e => do let _ ← h none; throw e

instance : MonadNameGenerator CompilerM where
  getNGen := return (← get).ngen
  setNGen ngen := modify fun s => { s with ngen }

instance : MonadEnv CompilerM where
  getEnv := return (← get).env
  modifyEnv f := modify fun s => { s with env := f s.env }

instance : MonadOptions CompilerM where
  getOptions := return {}

instance : MonadWithOptions CompilerM where
  withOptions _ x := x

instance : MonadRef CompilerM where
  getRef := return .missing
  withRef _ x := x

instance : AddMessageContext CompilerM where
  addMessageContext msgData := return msgData

instance : MonadTrace CompilerM where
  getTraceState := return {}
  modifyTraceState _ := return ()
  getInheritedTraceOptions := return {}

@[inline] def withPhase (phase : Phase) (x : CompilerM α) : CompilerM α :=
  withReader (fun ctx => { ctx with phase }) x

def getPhase : CompilerM Phase :=
  return (← read).phase

def getPurity : CompilerM Purity :=
  return (← getPhase).toPurity

def inBasePhase : CompilerM Bool :=
  return (← getPhase) matches .base

def getType (fvarId : FVarId) : CompilerM Expr := do
  let lctx := (← get).lctx
  let pu ← getPurity
  if let some decl := (lctx.letDecls pu)[fvarId]? then
    return decl.type
  else if let some decl := (lctx.params pu)[fvarId]? then
    return decl.type
  else if let some decl := (lctx.funDecls pu)[fvarId]? then
    return decl.type
  else
    throwError "unknown free variable {fvarId.name}"

def getBinderName (fvarId : FVarId) : CompilerM Name := do
  let lctx := (← get).lctx
  let pu ← getPurity
  if let some decl := (lctx.letDecls pu)[fvarId]? then
    return decl.binderName
  else if let some decl := (lctx.params pu)[fvarId]? then
    return decl.binderName
  else if let some decl := (lctx.funDecls pu)[fvarId]? then
    return decl.binderName
  else
    throwError "unknown free variable {fvarId.name}"

def findParam? (fvarId : FVarId) : CompilerM (Option (Param pu)) := do
  return ((← get).lctx.params pu)[fvarId]?

def findLetDecl? (fvarId : FVarId) : CompilerM (Option (LetDecl pu)) := do
  return ((← get).lctx.letDecls pu)[fvarId]?

def findFunDecl? (fvarId : FVarId) : CompilerM (Option (FunDecl pu)) := do
  return ((← get).lctx.funDecls pu)[fvarId]?

def findLetValue? (fvarId : FVarId) : CompilerM (Option (LetValue pu)) := do
  let some { value, .. } ← findLetDecl? fvarId | return none
  return some value

def getParam (fvarId : FVarId) : CompilerM (Param pu) := do
  let some param ← findParam? fvarId | throwError "unknown parameter {fvarId.name}"
  return param

def getLetDecl (fvarId : FVarId) : CompilerM (LetDecl pu) := do
  let some decl ← findLetDecl? fvarId | throwError "unknown let-declaration {fvarId.name}"
  return decl

def getFunDecl (fvarId : FVarId) : CompilerM (FunDecl pu) := do
  let some decl ← findFunDecl? fvarId | throwError "unknown local function {fvarId.name}"
  return decl

@[inline] def modifyLCtx (f : LCtx → LCtx) : CompilerM Unit := do
   modify fun s => { s with lctx := f s.lctx }

def eraseLetDecl (decl : LetDecl pu) : CompilerM Unit := do
  modifyLCtx fun lctx => lctx.eraseLetDecl decl

def eraseFunDecl (decl : FunDecl pu) (recursive := true) : CompilerM Unit := do
  modifyLCtx fun lctx => lctx.eraseFunDecl decl recursive

def eraseCode (code : Code pu) : CompilerM Unit := do
  modifyLCtx fun lctx => lctx.eraseCode code

def eraseParam (param : Param pu) : CompilerM Unit :=
  modifyLCtx fun lctx => lctx.eraseParam param

def eraseParams (params : Array (Param pu)) : CompilerM Unit :=
  modifyLCtx fun lctx => lctx.eraseParams params

def eraseCodeDecl (decl : CodeDecl pu) : CompilerM Unit := do
  match decl with
  | .let decl => eraseLetDecl decl
  | .jp decl | .fun decl _ => eraseFunDecl decl
  | .sset .. | .uset .. | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. => return ()

/--
Erase all free variables occurring in `decls` from the local context.
-/
def eraseCodeDecls (decls : Array (CodeDecl pu)) : CompilerM Unit := do
  decls.forM fun decl => eraseCodeDecl decl

def eraseDecl (decl : Decl pu) : CompilerM Unit := do
  eraseParams decl.params
  decl.value.forCodeM eraseCode

abbrev Decl.erase (decl : Decl pu) : CompilerM Unit :=
  eraseDecl decl

/--
A free variable substitution.
We use these substitutions when inlining definitions and "internalizing" LCNF code into `CompilerM`.
During the internalization process, we ensure all free variables in the LCNF code do not collide with existing ones
at the `CompilerM` local context.
Remark: in LCNF, (computationally relevant) data is in A-normal form, but this is not the case for types and type formers.
So, when inlining we often want to replace a free variable with a type or type former.

The substitution contains entries `fvarId ↦ e` s.t., `e` is a valid LCNF argument. That is,
it is a free variable, a type (or type former), or `lcErased`.

`Check.lean` contains a substitution validator.
-/
abbrev FVarSubst (pu : Purity) := Std.HashMap FVarId (Arg pu)

/--
Replace the free variables in `e` using the given substitution.

If `translator = true`, then we assume the free variables occurring in the range of the substitution are in another
local context. For example, `translator = true` during internalization where we are making sure all free variables
in a given expression are replaced with new ones that do not collide with the ones in the current local context.

If `translator = false`, we assume the substitution contains free variable replacements in the same local context,
and given entries such as `x₁ ↦ x₂`, `x₂ ↦ x₃`, ..., `xₙ₋₁ ↦ xₙ`, and the expression `f x₁ x₂`, we want the resulting
expression to be `f xₙ xₙ`. We use this setting, for example, in the simplifier.
-/
def normExprImp (s : FVarSubst pu) (e : Expr) (translator : Bool) (fuel : Nat := s.size) : Expr :=
  go e fuel
where
  goApp (e : Expr) (fuel : Nat) : Expr :=
    match _h : e with
    | .app f a => e.updateApp! (goApp f fuel) (go a fuel)
    | _ => go e fuel
  termination_by (fuel, sizeOf e, 1)
  decreasing_by all_goals (subst_vars; decreasing_tactic)

  go (e : Expr) (fuel : Nat) : Expr :=
    if e.hasFVar then
      match e with
      | .fvar fvarId => match s[fvarId]? with
        | some (.fvar fvarId') => if translator then .fvar fvarId' else match fuel with
          | 0 => .fvar fvarId'
          | fuel + 1 => go (.fvar fvarId') fuel
        | some (.type e _) => if translator then e else match fuel with
          | 0 => e
          | fuel + 1 => go e fuel
        | some .erased => erasedExpr
        | none => e
      | .lit .. | .const .. | .sort .. | .mvar .. | .bvar .. => e
      | .app f a => e.updateApp! (goApp f fuel) (go a fuel) |>.headBeta
      | .mdata _ b => e.updateMData! (go b fuel)
      | .proj _ _ b => e.updateProj! (go b fuel)
      | .forallE _ d b _ => e.updateForallE! (go d fuel) (go b fuel)
      | .lam _ d b _ => e.updateLambdaE! (go d fuel) (go b fuel)
      | .letE .. => unreachable! -- Valid LCNF does not contain `let`-declarations
    else
      e
  termination_by (fuel, sizeOf e, 0)

/--
Result type for `normFVar` and `normFVarImp`.
-/
inductive NormFVarResult where
  | /-- New free variable. -/
    fvar (fvarId : FVarId)
  | /--
    Free variable has been erased. This can happen when instantiating polymorphic code
    with computationally irrelevant stuff. -/
    erased
  deriving Inhabited

/--
Normalize the given free variable.
See `normExprImp` for documentation on the `translator` parameter.
This function is meant to be used in contexts where the input free-variable is computationally relevant.
This function panics if the substitution is mapping `fvarId` to an expression that is not another free variable.
That is, it is not a type (or type former), nor `lcErased`. Recall that a valid `FVarSubst` contains only
expressions that are free variables, `lcErased`, or type formers.
-/
def normFVarImp (s : FVarSubst pu) (fvarId : FVarId) (translator : Bool) (fuel : Nat := s.size) : NormFVarResult :=
  match s[fvarId]? with
  | some (.fvar fvarId') =>
    if translator then
      .fvar fvarId'
    else
      match fuel with
      | 0 => .fvar fvarId'
      | fuel + 1 => normFVarImp s fvarId' translator fuel
  -- Types and type formers are only preserved as hints and
  -- are erased in computationally relevant contexts.
  | some .erased | some (.type _ _) => .erased
  | none => .fvar fvarId

/--
Replace the free variables in `arg` using the given substitution.

See `normExprImp`
-/
def normArgImp (s : FVarSubst pu) (arg : Arg pu) (translator : Bool) (fuel : Nat := s.size) : Arg pu :=
  match arg with
  | .erased => arg
  | .fvar fvarId =>
    match s[fvarId]? with
    | some (arg'@(.fvar _)) =>
      if translator then arg' else match fuel with
        | 0 => arg'
        | fuel + 1 => normArgImp s arg' translator fuel
    | some (arg'@.erased) | some (arg'@(.type _ _)) => arg'
    | none => arg
  | .type e _ => arg.updateType! (normExprImp s e translator)

/--
Interface for monads that have a free substitutions.
-/
class MonadFVarSubst (m : Type → Type) (pu : outParam Purity) (translator : outParam Bool) where
  getSubst : m (FVarSubst pu)

export MonadFVarSubst (getSubst)

instance (m n) [MonadLift m n] [MonadFVarSubst m pu t] : MonadFVarSubst n pu t where
  getSubst := liftM (getSubst : m _)

class MonadFVarSubstState (m : Type → Type) (pu : outParam Purity) where
  modifySubst : (FVarSubst pu → FVarSubst pu) → m Unit

export MonadFVarSubstState (modifySubst)

instance (m n) [MonadLift m n] [MonadFVarSubstState m pu] : MonadFVarSubstState n pu where
  modifySubst f := liftM (modifySubst f : m _)

/--
Add the entry `fvarId ↦ fvarId'` to the free variable substitution.
-/
@[inline] def addFVarSubst [MonadFVarSubstState m ph] (fvarId : FVarId) (fvarId' : FVarId) : m Unit :=
  modifySubst fun s => s.insert fvarId (.fvar fvarId')

@[inline, inherit_doc normFVarImp] def normFVar [MonadFVarSubst m pu t] [Monad m] (fvarId : FVarId) : m NormFVarResult :=
  return normFVarImp (← getSubst) fvarId t

@[inline, inherit_doc normArgImp] def normArg [MonadFVarSubst m pu t] [Monad m] (arg : Arg pu) : m (Arg pu) :=
  return normArgImp (← getSubst) arg t

def mkFreshBinderName (binderName := `_x): CompilerM Name := do
  let declName := .num binderName (← get).nextIdx
  modify fun s => { s with nextIdx := s.nextIdx + 1 }
  return declName

def ensureNotAnonymous (binderName : Name) (baseName : Name) : CompilerM Name :=
  if binderName.isAnonymous then
    mkFreshBinderName baseName
  else
    return binderName

def mkParam (binderName : Name) (type : Expr) (borrow : Bool) : CompilerM (Param pu) := do
  let fvarId ← mkFreshFVarId
  let binderName ← ensureNotAnonymous binderName `_y
  let param := { fvarId, binderName, type, borrow }
  modifyLCtx fun lctx => lctx.addParam param
  return param

def mkLetDecl (binderName : Name) (type : Expr) (value : LetValue pu) : CompilerM (LetDecl pu) := do
  let fvarId ← mkFreshFVarId
  let binderName ← ensureNotAnonymous binderName `_x
  let decl := { fvarId, binderName, type, value }
  modifyLCtx fun lctx => lctx.addLetDecl decl
  return decl

def mkFunDecl (binderName : Name) (type : Expr) (params : Array (Param pu)) (value : Code pu) : CompilerM (FunDecl pu) := do
  let fvarId ← mkFreshFVarId
  let binderName ← ensureNotAnonymous binderName `_f
  let funDecl := ⟨fvarId, binderName, params, type, value⟩
  modifyLCtx fun lctx => lctx.addFunDecl funDecl
  return funDecl

def mkLetDeclErased : CompilerM (LetDecl pu) := do
  mkLetDecl (← mkFreshBinderName `_x) erasedExpr .erased

def mkReturnErased : CompilerM (Code pu) := do
  let auxDecl ← mkLetDeclErased
  return .let auxDecl (.return auxDecl.fvarId)

def Param.update (p : Param pu) (type : Expr) : CompilerM (Param pu) := do
  let p := { p with type }
  modifyLCtx fun lctx => lctx.addParam p
  return p

def Param.updateBorrow (p : Param pu) (borrow : Bool) : CompilerM (Param pu) := do
  if borrow = p.borrow then
    return p
  else
    let p := { p with borrow }
    modifyLCtx fun lctx => lctx.addParam p
    return p

def LetDecl.update (decl : LetDecl pu) (type : Expr) (value : LetValue pu) : CompilerM (LetDecl pu) := do
  let decl := { decl with type, value }
  modifyLCtx fun lctx => lctx.addLetDecl decl
  return decl

def LetDecl.updateValue (decl : LetDecl pu) (value : LetValue pu) : CompilerM (LetDecl pu) :=
  decl.update decl.type value

def FunDecl.update (decl : FunDecl pu) (type : Expr) (params : Array (Param pu)) (value : Code pu) : CompilerM (FunDecl pu) := do
  let decl := ⟨decl.fvarId, decl.binderName, params, type, value⟩
  modifyLCtx fun lctx => lctx.addFunDecl decl
  return decl

abbrev FunDecl.update' (decl : FunDecl pu) (type : Expr) (value : Code pu) : CompilerM (FunDecl pu) :=
  decl.update type decl.params value

abbrev FunDecl.updateValue (decl : FunDecl pu) (value : Code pu) : CompilerM (FunDecl pu) :=
  decl.update decl.type decl.params value

/--
If `result` is `.fvar fvarId`, then return `x fvarId`. Otherwise, it is `.erased`,
and method returns `let _x.i := .erased; return _x.i`.
-/
@[inline] def withNormFVarResult [MonadLiftT CompilerM m] [Monad m] (result : NormFVarResult) (x : FVarId → m (Code pu)) : m (Code pu) := do
  match result with
  | .fvar fvarId => x fvarId
  | .erased => mkReturnErased

def mkFreshJpName : CompilerM Name := do
  mkFreshBinderName `_jp

def mkAuxParam (type : Expr) (borrow := false) : CompilerM (Param pu) := do
  mkParam (← mkFreshBinderName `_y) type borrow

def getConfig : CompilerM ConfigOptions :=
  return (← read).config

def CompilerM.run (x : CompilerM α) (s : State) (phase : Phase := .base) (config : ConfigOptions := {}) :
    Except Exception α :=
  x { phase, config } |>.run' s

/--
Runs `x` as `Lean.Compiler.LCNF.CompilerM.run` does when called from `CoreM` inside of `CompilerM`:
with an empty local context and `nextIdx`, which are discarded afterwards, while the fields that
model the state of `CoreM` are shared.
-/
def CompilerM.runInCore (x : CompilerM α) (phase : Phase := .base) : CompilerM α := do
  let s ← get
  set { s with lctx := ({} : LCtx), nextIdx := 1 }
  let a ← withPhase phase x
  modify fun s' => { s' with lctx := s.lctx, nextIdx := s.nextIdx }
  return a

/--
An environment extension for local caching of key-value pairs, modelled as a list in the state of
`CompilerM`. As the original `PHashMap`-based extension, `find?` returns the value of the most
recent insertion of a key.
-/
structure CacheExtension (α β : Type) where
  getState : CompilerM.State → List (α × β)
  setState : CompilerM.State → List (α × β) → CompilerM.State

namespace CacheExtension

def insert [BEq α] (ext : CacheExtension α β) (a : α) (b : β) : CompilerM Unit := do
  modify fun s => ext.setState s ((a, b) :: ext.getState s)

def find? [BEq α] (ext : CacheExtension α β) (a : α) : CompilerM (Option β) := do
  return (ext.getState (← get)).lookup a

end CacheExtension

end Lean.Compiler.LCNF
