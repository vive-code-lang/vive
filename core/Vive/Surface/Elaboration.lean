-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Surface.Pass.Recursion
import Vive.Surface.Elaboration.Constants
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Elaboration.PrivateInputs
import Vive.Surface.Elaboration.Statements
import Vive.Surface.Elaboration.Templates
import Vive.Surface.Ownership.Signatures

namespace Vive.Surface.Elaboration

structure Work where
  path : String
  decl : Decl
  function : FunctionDecl
  heads : StatementHeads
  deriving Inhabited

structure Inferred where
  work : Work
  exprs : SiteMap (Var × Option CallTarget)
  bindings : SiteMap Var
  origins : SiteMap Token
  stored : Std.HashSet (Nat × Nat)
  synthetic : SiteMap Site
  calls : Array String
  task : Bool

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

abbrev FormalParams := Array (Token × Var × ParamMode)

def Work.addParameter (w : Work) (env : TypeEnv) (nativeProvider : Bool)
    (acc : FormalParams × Std.HashSet String) (p : ParamDecl) : Solve (FormalParams × Std.HashSet String) := do
  let (params, seen) := acc
  if seen.contains p.name.text then atSite p.name.toSite "S_DUPLICATE" "duplicate parameter"
  let ty := p.type.map (paramType env · p.mode)
  liftM <| w.checkParameter env (← get).path nativeProvider p ty
  return (params.push (p.name, ← fresh ty, p.mode), seen.insert p.name.text)

/-- An inherited result supplies an exact type for an omitted annotation.
    A private scalar helper can instead start with a fresh result slot. -/
def Work.checkedResult (w : Work) (env : TypeEnv) (path : String) : Except String (Option Ty) := do
  let fn := w.function
  let some res := fn.result | do
    if let some f := env.signatures[w.decl.name.text]? then return some f.result
    unless !w.decl.isPublic && fn.typeParameters.isEmpty && (fn.body matches .statements _) &&
        fn.params.all (·.mode == .value) && fn.effects.isNone do
      failAt path w.decl.name.toSite "S_SIGNATURE" "an explicit return contract is required"
    return none
  let result := env.resolve res
  if result matches .view _ | .host _ then failAt path w.decl.name.toSite "S_TYPE" "a borrowed descriptor cannot be returned"
  if (env.alternatives result).any (·.1 == w.decl.name.text) then
    failAt path w.decl.name.toSite "S_DUPLICATE" s!"{w.decl.name.text} also names an alternative of {result}; rename the helper"
  return some result

def formals (w : Work) : Solve Signature := do
  let q ← get
  let nativeProvider := (w.function.body matches .signature | .provider ..) && !q.externalNames.contains w.decl.name.text
  let (params, _) ← w.function.params.foldlM (w.addParameter q.env nativeProvider) (#[], {})
  let result ← liftM <| w.checkedResult q.env q.path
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

/-- Collect the effects and constraints appropriate to this source form. -/
def Work.checkBody (w : Work) : Solve Unit := do
  match w.function.body with
  | .statements body =>
    unless ← statements body true do atSite w.decl.name.toSite "S_RETURN" "function can finish without returning a value"
  | .framed _ lines =>
    for ln in lines do
      for n in Source.Targets.names ln.words do
        modify fun q => {q with calls := q.calls.insert n}
  | .forwarding t _ =>
    unless (← get).signatures.contains t.text do atSite t.toSite "S_FORWARD" s!"unknown forwarding target {t.text}"
    modify fun q => {q with calls := q.calls.insert t.text}
  | _ => pure ()

/-- Start a fresh set of per-function observations while retaining the shared solver. -/
def Work.start (w : Work) (result : Ty) (q : Problem) : Problem :=
  {q with path := w.path, heads := w.heads, functionName := w.decl.name.text, result, task := false,
          locals := {}, scope := {}, inside := 0, exprs := {}, bindings := {}, origins := {},
          stored := {}, synthetic := {}, calls := {}}

def Work.snapshot (w : Work) (q : Problem) : Inferred :=
  ⟨w,q.exprs,q.bindings,q.origins,q.stored,q.synthetic,q.calls.toArray,q.task⟩

def Work.generate (w : Work) (f : Signature) (result : Ty) : Solve Inferred := do
  modify (w.start result)
  for (name,v,_) in f.params do bind name v false true
  w.checkBody
  return w.snapshot (←get)

/-- Before body checking, resolve the return slot and any omitted
    views or parameters of a helper with an inferred scalar result. -/
def Work.checkContract (w : Work) (f : Signature) : Solve Ty := do
  let result ← known w.decl.name.toSite f.result "unresolved private result contract; add an annotation"
  let inputs <- get
  if Ownership.Signatures.privateViewInference w.decl w.function then
    for p in w.function.params, (_,v,_) in f.params do
      if p.type.isNone && p.mode == .view then
        let ty <- known p.name.toSite v "unresolved private resource view; add an annotation"
        unless Ownership.Signatures.inferredViewResource inputs.env ty do
          atSite p.name.toSite "S_RESOURCE" "inferred view inputs require an ordinary finalized resource"
  if w.function.result.isNone && !(← get).env.signatures.contains w.decl.name.text then
    unless (← get).env.isScalar result do
      atSite w.decl.name.toSite "S_UNSUPPORTED" "inferred private results require a scalar contract"
    for (name,v,_) in f.params do
      let ty ← known name.toSite v "unresolved private parameter contract; add an annotation"
      unless (← get).env.isScalar ty do
        atSite name.toSite "S_UNSUPPORTED" "inferred private results require scalar value parameters"
  return result

def infer (w : Work) : Solve Inferred := do
  modify fun q => {q with path := w.path}
  let f := (← get).signatures.get! w.decl.name.text
  let result ← w.checkContract f
  w.generate f result

/-- Resolve each inference variable in the recorded site map. -/
def Inferred.resolveSites (row : Inferred) : Solve (SiteMap ExprInfo) :=
  row.exprs.foldM (fun exprs site (v,target) => do
    let ty ← known (row.synthetic.getD site (Site.atPosition site.1 site.2)) v
    return exprs.insert site ⟨ty,none,target⟩) {}

def finish (row : Inferred) : Solve CheckedFunction := do
  let w := row.work
  modify fun q => {q with path := w.path}
  let q ← get
  let sig := q.signatures.get! w.decl.name.text
  let exprs ← row.resolveSites
  let mut bindings := {}
  for (site,v) in row.bindings do
    let ty ← known (row.synthetic.getD site (Site.atPosition site.1 site.2)) v
    bindings := bindings.insert site ty
  let ps ← sig.params.mapM fun (t,v,_) => do
    let ty ← known t.toSite v "unresolved private parameter contract; add an annotation"
    return (t.text,ty)
  let body := match w.function.body with | .statements xs => xs | _ => #[]
  let folded ← liftM <| constants ⟨w.path,q.env,row.stored,exprs,q.binder?,q.needs⟩ body
  if q.binder?.isSome then modify fun st => {st with needs := folded.needs}
  return {path := w.path,decl := w.decl,params := ps,result := ← known w.decl.name.toSite sig.result,exprs := folded.exprs,bindings,origins := row.origins,
          calls := row.calls,effects := if row.task then #["spawn"] else #[]}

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

def Work.solveBody (w : Work) : Solve CheckedFunction := do
  let row ← infer w
  solveConstraints
  finish row

def BodyChecker.check (c : BodyChecker) (path : String) (header : Decl) (stmts : Array Stmt) : Except String CheckedFunction := do
  let .function f := header.value | unreachable!
  let f := {f with body := .statements stmts}
  let w : Work := ⟨path,{header with value := .function f},f,{}⟩
  return (← Pass.finish w.solveBody c.problem).1

def NumericTemplate.rigid (t : NumericTemplate) := Ty.named s!"numeric parameter '{t.binder.text}'"

/-- A transported scheme has one numeric binder and no callee environment.
    Check with a fresh rigid identity distinct even from intrinsic Bool. Only
    requirements escape this pass. Closed instances use the original source. -/
def schemeWork (path : String) (source : ParsedModule) (d : Decl) : Except String (Work × Ty) := do
  let templates ← Templates.collect #[(path,source)] {} (.ofList [d.name.text])
  let scheme := templates.get! d.name.text
  unless (← Templates.calls {} scheme templates.contains).isEmpty do
    failAt path d.name.toSite "S_UNSUPPORTED" "package schemes cannot depend on helper procedures"
  let binder := scheme.rigid
  let decl ← Templates.instantiate scheme binder d.name.text
  let .function fn := decl.value | unreachable!
  return (⟨path,decl,fn,source.statementHeads⟩, binder)

def checkScheme (path : String) (source : ParsedModule) (d : Decl) : Except String NumericRequirements := do
  let (w,binder) ← schemeWork path source d
  let checker ← prepare #[w] {} {}
  let (_,q) ← Pass.finish w.solveBody {checker.problem with binder? := some binder}
  unless q.needs.possible do
    failAt path d.name.toSite "S_TYPE" s!"no numeric domain satisfies the requirements of {d.name.text}"
  return q.needs

def installSignature (types : TypeEnv) (f : CheckedFunction) : TypeEnv :=
  match f.decl.value with
  | .function fn =>
    let signature := {params := f.params,result := f.result,modes := fn.params.map (·.mode),
                      effects := (fn.effects.getD #[]).map (·.text) : FunctionType}
    {types with signatures := types.signatures.insert f.decl.name.text signature}
  | _ => types

def assemble (env : TypeEnv) (functions : Array CheckedFunction) : CheckedModule :=
  {types := functions.foldl installSignature env,functions}

/-- Requests are visited in order. Inferring a new instance can append
    requests to the same queue. Every occurrence records its final target. -/
structure Instances where
  rows : Array Inferred := #[]
  names : Std.HashMap (String × Ty) String := {}
  origins : Std.HashMap String TemplateOrigin := {}
  instantiated : Std.HashSet String := {}
  target : Std.HashMap String (SiteMap String) := {}
  cursor : Nat := 0
  deriving Inhabited

def Instances.record (plan : Instances) (request : TemplateCall) (name : String) : Instances :=
  let origin := plan.origins.get! name
  let requests := origin.requests.push ⟨request.functionName,request.path,request.site⟩
  let target := plan.target.alter request.functionName fun found => some ((found.getD {}).insert request.site.key name)
  {plan with cursor := plan.cursor+1,origins := plan.origins.insert name {origin with requests},target}

def Instances.resolve (sources : Array (String × ParsedModule)) (templates : Std.HashMap String NumericTemplate)
    (plan : Instances) (request : TemplateCall) : Solve Instances := do
  modify fun q => {q with path := request.path}
  let argument ← Calls.instanceArgument request
  let template := templates.get! request.template.text
  let key := (request.template.text,argument)
  if let some name := plan.names[key]? then return plan.record request name
  let name := key.1 ++ "$instance" ++ toString plan.names.size
  let decl ← liftM <| Templates.instantiate template argument name
  let .function fn := decl.value | unreachable!
  let heads := sources.findSome? fun (path,m) => if path == template.path then some m.statementHeads else none
  let w : Work := ⟨template.path,decl,fn,heads.getD {}⟩
  let signature ← formals w
  -- Earlier batches fixed the operand types in the shared store. Only this
  -- instance can introduce new conversion hints or operation requirements.
  modify fun q => {q with signatures := q.signatures.insert name signature, constraints := #[], defaults := #[]}
  let row ← infer w
  solveConstraints
  let origin := {source := template.decl,binder := template.binder.text,argument : TemplateOrigin}
  let plan := {plan with rows := plan.rows.push row,names := plan.names.insert key name,
                         instantiated := plan.instantiated.insert key.1,origins := plan.origins.insert name origin}
  return plan.record request name

def Instances.step (sources : Array (String × ParsedModule)) (templates : Std.HashMap String NumericTemplate)
    (plan : Instances) : Solve (ForInStep Instances) := do
  let calls := (← get).templateCalls
  if h : plan.cursor < calls.size then
    return .yield (← plan.resolve sources templates calls[plan.cursor])
  return .done plan

/-- Replace template calls at the same sites used by type inference. -/
def Inferred.specialize (row : Inferred) (templates : Std.HashMap String NumericTemplate)
    (replacements : SiteMap String) : Inferred :=
  let exprs := row.exprs.fold (fun acc site info =>
    acc.insert site (info.1,match replacements[site]? with | some name => some (.procedure name) | none => info.2)) {}
  let calls := row.calls.filter (!templates.contains ·)
  let calls := replacements.fold (fun cs _ name => if cs.contains name then cs else cs.push name) calls
  {row with exprs,calls}

def Instances.emit (plan : Instances) (templates : Std.HashMap String NumericTemplate) (row : Inferred) :
    Solve CheckedFunction := do
  let replacements := plan.target.getD row.work.decl.name.text {}
  let f ← finish (row.specialize templates replacements)
  return {f with templateOrigin := plan.origins[f.decl.name.text]?}

def solveGroup (sources : Array (String × ParsedModule)) (work : Array Work)
    (templates : Std.HashMap String NumericTemplate) (publicNames : Std.HashSet String) :
    Solve (Array CheckedFunction × Std.HashSet String) := do
  privateInputs (work.map (·.decl))
  let rows ← work.mapM infer
  solveConstraints
  let plan ← Pass.Recursion.loop (Instances.step sources templates) {rows}
  for (name,template) in templates do
    unless plan.instantiated.contains name || publicNames.contains name do
      liftM <| failAt template.path template.binder.toSite "S_INFERENCE" "unused numeric template has no checked closed instance"
  let functions ← plan.rows.mapM (plan.emit templates)
  return (functions,Std.HashSet.ofList plan.origins.keys)

def checkPrepared (sources : Array (String × ParsedModule)) (env : TypeEnv) (externalNames : Std.HashSet String := {})
    (publicNames : Std.HashSet String := {}) : Except String CheckedModule := do
  let templates ← Templates.collect sources env publicNames
  let work := workList sources
  let checker ← prepare work env externalNames templates
  let ((functions,instances),_) ← Pass.finish (solveGroup sources work templates publicNames) checker.problem
  let checked := assemble env functions
  Templates.checkPure checked.types checked.functions instances
  Templates.checkPublicPure checked.types checked.functions templates publicNames
  let numericSchemes ← Templates.exported checked.types templates publicNames
  return {checked with numericSchemes}

def checkProgram (sources : Array (String × ParsedModule)) (imports : TypeEnv := {}) : Except String CheckedModule := do
  checkPrepared sources (← environment sources imports)

def check (path : String) (m : ParsedModule) (imports : TypeEnv := {}) :=
  checkProgram #[(path,m)] imports

end Vive.Surface.Elaboration
