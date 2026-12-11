-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Elaboration.Problem
import Vive.Surface.Ownership.Signatures

/-! Allocate shared signature cells and decide when a body can use them. -/

namespace Vive.Surface.Elaboration

structure Work where
  path : String
  decl : Decl
  function : FunctionDecl
  heads : StatementHeads
  deriving Inhabited

/-- Check the access mode and any declared contract before allocating
    the corresponding signature slot. -/
def Work.checkParameter (w : Work) (env : TypeEnv) (path : String) (nativeProvider : Bool) (p : ParamDecl)
    (ty : Option Ty) : Except String Unit := do
  if let some t := ty then
    if let some parent := p.origin then
      unless env.residents[t.spelling]?.any (·.kind == .anchored) do
        failAt path parent.toSite "S_RESOURCE" "only an anchored resident input can name its parent"
    match t with
    | .view .bytes | .view .words =>
      if p.mode != .view then failAt path p.name.toSite "S_VIEW" "read-only roots require explicit view access"
    | .view .mutableBytes => pure ()
    | .host _ => if p.mode != .view then failAt path p.name.toSite "S_VIEW" "host inputs require explicit view access"
    | _ =>
      if env.isOutcome t && (Ownership.coreType? env t).isSome then
        if nativeProvider then
          failAt path p.name.toSite "S_UNSUPPORTED" "owning outcome parameters require a Source implementation"
        unless p.mode == .take do
          failAt path p.name.toSite "S_RESOURCE" "owning input requires explicit take"
      else if env.isOutcome t then
        if nativeProvider || p.mode != .value then
          failAt path p.name.toSite "S_UNSUPPORTED" "copyable outcome inputs require a Surface body and value access"
      if env.isRecord t && (nativeProvider || ((Ownership.coreType? env t).isNone && p.mode != .value)) then
        failAt path p.name.toSite "S_UNSUPPORTED" "copyable record inputs require a Surface body and value access"
      if env.isResource t && p.mode == .value then failAt path p.name.toSite "S_RESOURCE" "opaque owner parameters require explicit access modes"
      if env.isScalar t && p.mode != .value then failAt path p.name.toSite "S_RESOURCE" "access modes require an opaque owner input"
  else
    if w.decl.isPublic || nativeProvider then failAt path p.name.toSite "S_SIGNATURE" "public or provider parameters require explicit contracts"
    unless p.mode == .value ||
        (p.mode == .view && Ownership.Signatures.privateViewInference w.decl w.function) do
      failAt path p.name.toSite "S_RESOURCE" "access modes require an explicit owner or view type"

def Work.addParameter (w : Work) (env : TypeEnv) (nativeProvider : Bool)
    (acc : FormalParams × Std.HashSet String) (p : ParamDecl) : Solve (FormalParams × Std.HashSet String) := do
  let (params, seen) := acc
  if seen.contains p.name.text then atSite p.name.toSite "S_DUPLICATE" "duplicate parameter"
  let ty := p.type.map (paramType env · p.mode)
  liftM <| w.checkParameter env (← get).path nativeProvider p ty
  return (params.push (p.name, ← fresh ty, p.mode), seen.insert p.name.text)

def Work.checkResultName (w : Work) (env : TypeEnv) (path : String) (result : Ty) : Except String Unit := do
  if (env.alternatives result).any (·.1 == w.decl.name.text) then
    failAt path w.decl.name.toSite "S_DUPLICATE" s!"{w.decl.name.text} also names an alternative of {result}; rename the helper"

/-- An inherited result supplies an exact type for an omitted annotation.
    A private value helper can instead start with a fresh result slot. -/
def Work.checkedResult (w : Work) (env : TypeEnv) (path : String) : Except String (Option Ty) := do
  let fn := w.function
  let some res := fn.result | do
    if let some f := env.signatures[w.decl.name.text]? then return some f.result
    unless !w.decl.isPublic && fn.typeParameters.isEmpty && (fn.body matches .statements _) &&
        fn.params.all ParamDecl.permitsInferredReturn && fn.effects.isNone do
      failAt path w.decl.name.toSite "S_SIGNATURE" "an explicit return contract is required"
    return none
  let result := env.resolve res
  if result matches .view _ | .host _ then failAt path w.decl.name.toSite "S_TYPE" "a borrowed descriptor cannot be returned"
  w.checkResultName env path result
  return some result

def formals (w : Work) : Solve Signature := do
  let {env,path,externalNames,..} ← get
  let nativeProvider := (w.function.body matches .signature | .provider ..) && !externalNames.contains w.decl.name.text
  let (params, _) ← w.function.params.foldlM (w.addParameter env nativeProvider) (#[], {})
  let result ← liftM <| w.checkedResult env path
  return ⟨params, ← fresh result⟩

def importedFormals (f : FunctionType) : Solve Signature := do
  let args ← f.params.zipIdx.mapM fun ((key, ty), i) =>
    return ((Site.atPosition 1 1).token key, ← fresh (some ty), f.modes[i]?.getD .value)
  return ⟨args, ← fresh (some f.result)⟩

def registerWork (w : Work) : Solve Unit := do
  modify fun q => {q with path := w.path}
  if (← get).signatures.contains w.decl.name.text then
    atSite w.decl.name.toSite "S_DUPLICATE" "duplicate callable declaration"
  let f ← formals w
  modify fun q => {q with signatures := q.signatures.insert w.decl.name.text f}

def registerImport (name : String) (f : FunctionType) : Solve Unit := do
  unless (← get).signatures.contains name do
    let sig ← importedFormals f
    modify fun q => {q with signatures := q.signatures.insert name sig}

def registerSignatures (work : Array Work) : Solve Unit := do
  let env := (← get).env
  for w in work do registerWork w
  for (n, f) in env.signatures do registerImport n f

namespace Contract
open Ownership.Signatures

abbrev readInput (name : Token) (v : Var) : Solve Ty :=
  known name.toSite v "unresolved private parameter contract; add an annotation"

abbrev readResult (w : Work) (sig : Signature) : Solve Ty :=
  known w.decl.name.toSite sig.result "unresolved private result contract; add an annotation"

@[inline] def visitInputs (check : ParamDecl → InputSlot → Solve Unit)
    (params : Array ParamDecl) (slots : FormalParams) : Solve Unit := do
  for p in params, input in slots do check p input

def checkView (env : TypeEnv) (p : ParamDecl) (input : InputSlot) : Solve Unit := do
  if p.type.isNone && p.mode == .view then
    let ty ← known p.name.toSite input.2.1 "unresolved private resource view; add an annotation"
    unless inferredViewResource env ty do
      atSite p.name.toSite "S_RESOURCE" "inferred view inputs require an ordinary finalized resource"

def checkViews (w : Work) (sig : Signature) : Solve Unit := do
  let env := (← get).env
  if privateViewInference w.decl w.function then
    visitInputs (checkView env) w.function.params sig.params

def requireValue (t : Ty) (site : Site) (msg : String) : Solve Unit := do
  unless inferredValue (← get).env t do atSite site "S_UNSUPPORTED" msg

def checkValueInput (p : ParamDecl) (input : InputSlot) : Solve Unit := do
  if p.mode == .value then
    let ty ← readInput p.name input.2.1
    requireValue ty p.name.toSite "an inferred result requires copyable value inputs"

def checkValues (w : Work) (sig : Signature) (result : Ty) : Solve Unit := do
  if w.function.result.isNone && !(← get).env.signatures.contains w.decl.name.text then
    requireValue result w.decl.name.toSite "an inferred result must be a copyable value"
    liftM <| w.checkResultName (← get).env w.path result
    visitInputs checkValueInput w.function.params sig.params

end Contract

/-- Before checking the body, resolve its result, any inferred resource views
    and the copyable inputs required by an inferred result. -/
def Work.checkContract (w : Work) (sig : Signature) : Solve Ty := do
  let result ← Contract.readResult w sig
  Contract.checkViews w sig
  Contract.checkValues w sig result
  return result

/-- A group of fully declared functions shares signatures, but its local inference
    variables and constraints belong to the body that introduces them. -/
structure BodyChecker where
  problem : Problem

def prepare (work : Array Work) (env : TypeEnv) (externalNames : Std.HashSet String)
    (templates : Std.HashMap String NumericTemplate := {}) : Except String BodyChecker := do
  let tags := env.sums.fold (fun s _ rows => rows.foldl (fun s row => s.insert row.1) s)
    (Std.HashSet.ofList ["Ok","Err"])
  return ⟨(← Pass.finish (registerSignatures work) {env,tags,externalNames,templates}).2⟩

def Work.collect (source : String × ParsedModule) (rows : Array Work) (d : Decl) : Array Work :=
  match d.value with
  | .function fn =>
    if fn.typeParameters.isEmpty then rows.push ⟨source.1,d,fn,source.2.statementHeads⟩ else rows
  | _ => rows

def workList (sources : Array (String × ParsedModule)) : Array Work :=
  sources.foldl (fun rows source => source.2.declarations.foldl (Work.collect source) rows) #[]

/-- A frame has already supplied the type of every parameter, including those
    of forward callees. Only locals can introduce new unknowns in its body. -/
def prepareBodies (path : String) (headers : Array Decl) (env : TypeEnv) : Except String BodyChecker := do
  let work := headers.map fun d =>
    match d.value with
    | .function f => (⟨path,d,f,{}⟩ : Work)
    | _ => unreachable!
  prepare work env {}

end Vive.Surface.Elaboration
