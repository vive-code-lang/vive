-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Surface.Elaboration.Constants
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Elaboration.PrivateInputs
import Vive.Surface.Elaboration.Patterns
import Vive.Surface.Elaboration.Templates
import Vive.Surface.Ownership.Signatures

namespace Vive.Surface.Elaboration

private structure Work where
  path : String
  decl : Decl
  function : FunctionDecl
  heads : StatementHeads
  deriving Inhabited

private structure Inferred where
  work : Work
  exprs : SiteMap (Var × Option CallTarget)
  bindings : SiteMap Var
  origins : SiteMap Token
  stored : Std.HashSet (Nat × Nat)
  synthetic : SiteMap Site
  calls : Array String
  task : Bool
  hasPattern : Bool

private def formals (w : Work) : Solve Signature := do
  let env := (← get).env
  let fn := w.function
  let nativeProvider := (fn.body matches .signature | .provider ..) && !(← get).externalNames.contains w.decl.name.text
  let mut params := #[]
  let mut seen : Std.HashSet String := {}
  for p in fn.params do
    if seen.contains p.name.text then atSite p.name.toSite "S_DUPLICATE" "duplicate parameter"
    seen := seen.insert p.name.text
    let ty := p.type.map (paramType env · p.mode)
    if let some t := ty then
      match t with
      | .view .bytes | .view .words =>
        if p.mode != .view then atSite p.name.toSite "S_VIEW" "read-only roots require explicit view access"
      | .view .mutableBytes => pure ()
      | .host _ => if p.mode != .view then atSite p.name.toSite "S_VIEW" "host inputs require explicit view access"
      | _ =>
        let ownedProductResult := match t with
          | .result ok _ => (env.fields ok)[0]?.any (fun f => env.isResource f.2)
          | _ => false
        let storedOwnerInput := Ownership.storedNamedOwner env t &&
          p.mode == .take && (fn.body matches .statements _)
        if env.isOutcome t && !ownedProductResult && !storedOwnerInput then
          if (env.alternatives t).any (·.2.any env.isResource) then
            atSite p.name.toSite "S_RESOURCE" "an owning alternative requires a destructive match"
          if nativeProvider || p.mode != .value then
            atSite p.name.toSite "S_UNSUPPORTED" "copyable outcome inputs require a Surface body and value access"
        if env.isRecord t && nativeProvider then atSite p.name.toSite "S_UNSUPPORTED" "record inputs require a Surface value helper"
        if env.isResource t && p.mode == .value then atSite p.name.toSite "S_RESOURCE" "opaque owner parameters require explicit access modes"
        if env.isScalar t && p.mode != .value then atSite p.name.toSite "S_RESOURCE" "access modes require an opaque owner input"
    else
      if w.decl.isPublic || nativeProvider then atSite p.name.toSite "S_SIGNATURE" "public or provider parameters require explicit contracts"
      if p.mode == .view && !env.hosts.isEmpty then atSite p.name.toSite "S_SIGNATURE" "incoming host views require an explicit contract"
      if p.mode == .view && env.signatures.fold (fun found _ sig => found || sig.params.any (fun x => x.2 matches .view _)) false then
        atSite p.name.toSite "S_VIEW" "incoming views require an explicit contract"
      unless p.mode == .value ||
          (p.mode == .view && Ownership.Signatures.privateViewInference env w.decl fn) do
        atSite p.name.toSite "S_RESOURCE" "access modes require an explicit owner or view type"
    params := params.push (p.name,← fresh ty,p.mode)
  let some res := fn.result | do
    if let some f := env.signatures[w.decl.name.text]? then return ⟨params,← fresh (some f.result)⟩
    unless !w.decl.isPublic && fn.typeParameters.isEmpty && (fn.body matches .statements _) &&
        fn.params.all (·.mode == .value) && fn.effects.isNone do
      atSite w.decl.name.toSite "S_SIGNATURE" "an explicit return contract is required"
    return ⟨params,← fresh⟩
  let result := env.resolve res
  if result matches .view _ | .host _ then atSite w.decl.name.toSite "S_TYPE" "a borrowed descriptor cannot be returned"
  if let .result ok _ := result then
    if env.isResource ok && !nativeProvider then
      atSite w.decl.name.toSite "S_RESOURCE" "owner results require a private acquisition prototype"
  if (env.alternatives result).any (·.1 == w.decl.name.text) then
    atSite w.decl.name.toSite "S_DUPLICATE" s!"{w.decl.name.text} also names an alternative of {result}; rename the helper"
  return ⟨params,← fresh (some result)⟩

private def signatures (work : Array Work) : Solve Unit := do
  let env := (← get).env
  for w in work do
    modify fun q => {q with path := w.path}
    let f ← formals w
    modify fun q => {q with signatures := q.signatures.insert w.decl.name.text f}
  for (n,f) in env.signatures do
    unless (← get).signatures.contains n do
      let mut args := #[]
      for ((key,ty),i) in f.params.zipIdx do
        args := args.push ((Site.atPosition 1 1).token key,← fresh (some ty),f.modes[i]?.getD .value)
      let result ← fresh (some f.result)
      modify fun q => {q with signatures := q.signatures.insert n ⟨args,result⟩}

private def infer (w : Work) : Solve Inferred := do
  modify fun q => {q with path := w.path}
  let f := (← get).signatures.get! w.decl.name.text
  let result ← known w.decl.name.toSite f.result "unresolved private result contract; add an annotation"
  let inputs <- get
  if Ownership.Signatures.privateViewInference inputs.env w.decl w.function then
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
  modify fun q => {q with path := w.path,heads := w.heads,locals := {},scope := {},exprs := {},bindings := {},origins := {},
                          stored := {},synthetic := {},calls := {},inside := 0,result,task := false,hasPattern := false,
                          functionName := w.decl.name.text,
                          markedScope := false,propagation := none,rhs := none}
  for (name,v,_) in f.params do bind name v false true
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
  let q ← get
  if q.markedScope then
    if let some s := q.propagation then atSite s "S_SCOPE" "failure-scope propagation requires a complete statement operand"
  return ⟨w,q.exprs,q.bindings,q.origins,q.stored,q.synthetic,q.calls.toArray,q.task,q.hasPattern⟩

private def solveDefaults : Solve Unit := do
  let mut targets : Std.HashMap Nat Ty := {}
  for (path,site,v,dest) in (← get).defaults do
    let r ← root v
    if (← typeOf r).isNone then
      if let some old := targets[r]? then
        if old != dest then liftM <| failAt path site "S_INFERENCE" "ambiguous conversion operand contract; add an annotation"
      targets := targets.insert r dest
  for (v,t) in targets do specify (Site.atPosition 1 1) v t

private def finish (row : Inferred) : Solve CheckedFunction := do
  let w := row.work
  modify fun q => {q with path := w.path}
  let q ← get
  let sig := q.signatures.get! w.decl.name.text
  let mut exprs := {}
  for (site,(v,target)) in row.exprs do
    let ty ← known (row.synthetic.getD site (Site.atPosition site.1 site.2)) v
    exprs := exprs.insert site ⟨ty,none,target⟩
  let mut bindings := {}
  for (site,v) in row.bindings do
    let ty ← known (row.synthetic.getD site (Site.atPosition site.1 site.2)) v
    bindings := bindings.insert site ty
  let ps ← sig.params.mapM fun (t,v,_) => do
    let ty ← known t.toSite v "unresolved private parameter contract; add an annotation"
    return (t.text,ty)
  if Ownership.Signatures.privateViewInference q.env w.decl w.function &&
      !Ownership.Signatures.privateViewContract q.env w.decl w.function ps then
    atSite w.decl.name.toSite "S_RESOURCE" "private view inference requires an ordinary resource and scalar value inputs"
  let body := match w.function.body with | .statements xs => xs | _ => #[]
  let resolved ← liftM <| constants w.path q.env body row.stored exprs
  return {path := w.path,decl := w.decl,params := ps,result := ← known w.decl.name.toSite sig.result,exprs := resolved,bindings,origins := row.origins,
          hasPattern := row.hasPattern,calls := row.calls,effects := if row.task then #["spawn"] else #[]}

structure CallSite where
  path : String
  name : Token
  calls : Array String
  deriving Inhabited

def CallSite.ofFunction (f : CheckedFunction) : CallSite := ⟨f.path,f.decl.name,f.calls⟩

/-- Source calls are acyclic. Calculate height bottom-up once per name, including
    declarations with shared callees. -/
def validateCalls (functions : Array CallSite) : Except String Unit := do
  let mut parents : Std.HashMap String (Array String) := {}
  let mut pending : Std.HashMap String Nat := {}
  let mut depth : Std.HashMap String Nat := {}
  let byName := functions.foldl (fun names f => names.insert f.name.text) ({} : Std.HashSet String)
  let mut ready := #[]
  for f in functions do
    let n := f.name.text
    let localCalls := f.calls.filter (byName.contains ·)
    pending := pending.insert n localCalls.size
    if localCalls.isEmpty then ready := ready.push n
    for c in localCalls do parents := parents.alter c fun p => some ((p.getD #[]).push n)
  let mut at_ := 0
  while at_ < ready.size do
    let n := ready[at_]!; at_ := at_+1
    let d := depth.getD n 1
    for p in parents.getD n #[] do
      depth := depth.insert p (max (d+1) (depth.getD p 1))
      let count := pending.get! p - 1
      pending := pending.insert p count
      if count == 0 then ready := ready.push p
  for f in functions do
    if pending.getD f.name.text 0 > 0 then failAt f.path f.name.toSite "S_UNSUPPORTED" "recursive calls are outside scalar-0"
    if depth.getD f.name.text 1 > 12 then failAt f.path f.name.toSite "S_LIMIT" "inline call depth exceeds 12"

private def solveConstraints : Solve Unit := do
  solveDefaults
  for (path,c) in (← get).constraints do checkConstraint path c

/-- A group of fully declared functions shares signatures, but its local inference
    variables and constraints belong to the body that introduces them. -/
structure BodyChecker where
  private problem : Problem

private def prepare (work : Array Work) (env : TypeEnv) (externalNames : Std.HashSet String)
    (templates : Std.HashMap String NumericTemplate := {}) : Except String BodyChecker := do
  let tags := env.sums.fold (fun s _ rows => rows.foldl (fun s row => s.insert row.1) s)
    (Std.HashSet.ofList ["Ok","Err"])
  return ⟨(← Pass.finish (signatures work) {env,tags,externalNames,templates}).2⟩

private def workList (sources : Array (String × ParsedModule)) := Id.run do
  let mut work := #[]
  for (path,m) in sources do
    for d in m.declarations do
      if let .function f := d.value then
        if f.typeParameters.isEmpty then work := work.push (⟨path,d,f,m.statementHeads⟩ : Work)
  return work

/-- A frame has already supplied the type of every parameter, including those
    of forward callees. Only locals can introduce new unknowns in its body. -/
def prepareBodies (path : String) (headers : Array Decl) (env : TypeEnv) : Except String BodyChecker := do
  let work := headers.map fun d =>
    match d.value with
    | .function f => (⟨path,d,f,{}⟩ : Work)
    | _ => unreachable!
  prepare work env {}

def BodyChecker.check (c : BodyChecker) (path : String) (header : Decl) (stmts : Array Stmt) : Except String CheckedFunction := do
  let .function f := header.value | unreachable!
  let f := {f with body := .statements stmts}
  let body : Solve CheckedFunction := do
    let row ← infer ⟨path,{header with value := .function f},f,{}⟩
    solveConstraints
    finish row
  return (← Pass.finish body c.problem).1

def chargePatterns (env : TypeEnv) (f : CheckedFunction) (used : Nat) : Except String Nat :=
  match f.decl.value with
  | .function {body := .statements body,..} => patternCharge f.path env f used body
  | _ => pure used

private def assemble (env : TypeEnv) (functions : Array CheckedFunction) : Except String CheckedModule := do
  let mut patterns := 0
  for f in functions do
    if f.hasPattern then patterns ← chargePatterns env f patterns
  let mut types := env
  for f in functions do
    let .function fn := f.decl.value | continue
    let signature := {params := f.params,result := f.result,modes := fn.params.map (·.mode),
                      effects := (fn.effects.getD #[]).map (·.text) : FunctionType}
    types := {types with signatures := types.signatures.insert f.decl.name.text signature}
  if functions.any (!·.calls.isEmpty) then
    validateCalls (functions.map CallSite.ofFunction)
  return {types := types,functions := functions}

def checkPrepared (sources : Array (String × ParsedModule)) (env : TypeEnv) (externalNames : Std.HashSet String := {})
    (publicNames : Std.HashSet String := {}) : Except String CheckedModule := do
  let templates ← Templates.collect sources env publicNames
  let work := workList sources
  let checker ← prepare work env externalNames templates
  let run := do
    privateInputs (work.map (·.decl))
    let mut rows ← work.mapM infer
    -- Original callable identities bound the graph before any closed expansion.
    if !templates.isEmpty then
      let mut graph := rows.map fun row => (⟨row.work.path,row.work.decl.name,row.calls⟩ : CallSite)
      for (_,template) in templates do
        let calls ← liftM <| Templates.calls env template
        graph := graph.push ⟨template.path,template.decl.name,calls⟩
      liftM <| validateCalls graph
    solveConstraints
    let mut instances : Std.HashMap (String × Ty) String := {}
    let mut origins : Std.HashMap String TemplateOrigin := {}
    let mut counts : Std.HashMap String Nat := {}
    let mut target : Std.HashMap String (SiteMap String) := {}
    let mut cost := 0
    let mut cursor := 0
    while cursor < (← get).templateCalls.size do
      let request := (← get).templateCalls[cursor]!
      cursor := cursor+1
      if cursor > Templates.requests then
        liftM <| failAt request.path request.site "S_LIMIT" "numeric template requests exceed 4096"
      modify fun q => {q with path := request.path}
      let argument ← known request.site request.variable "unresolved numeric template argument; add a concrete context"
      let template := templates.get! request.template.text
      let key := (request.template.text,argument)
      let name ← if let some name := instances[key]? then pure name else do
        if counts.getD key.1 0 >= Templates.perTemplate || instances.size >= Templates.perGraph then
          liftM <| failAt request.path request.site "S_LIMIT" "numeric template instances exceed 16 per template or 64 per graph"
        let shape ← liftM <| Templates.shape template
        if cost+shape.nodes > Templates.clonedNodes then
          liftM <| failAt request.path request.site "S_LIMIT" "numeric template cloned syntax exceeds 16384 nodes"
        cost := cost+shape.nodes
        let name := key.1 ++ "$instance" ++ toString instances.size
        let decl ← liftM <| Templates.instantiate template argument name
        let .function fn := decl.value | unreachable!
        let heads := sources.findSome? fun (path,m) => if path == template.path then some m.statementHeads else none
        let w : Work := ⟨template.path,decl,fn,heads.getD {}⟩
        let signature ← formals w
        modify fun q => {q with signatures := q.signatures.insert name signature}
        rows := rows.push (← infer w)
        solveConstraints
        instances := instances.insert key name
        counts := counts.insert key.1 (counts.getD key.1 0+1)
        origins := origins.insert name {declaration := key.1,binder := template.binder.text,argument}
        pure name
      let origin := origins.get! name
      origins := origins.insert name {origin with requests := origin.requests.push ⟨request.functionName,request.path,request.site⟩}
      target := target.alter request.functionName fun found => some ((found.getD {}).insert request.site.key name)
    for (name,template) in templates do
      unless counts.contains name || publicNames.contains name do
        liftM <| failAt template.path template.binder.toSite "S_INFERENCE" "unused numeric template has no checked closed instance"
    let mut functions := #[]
    for row in rows do
      let replacements := target.getD row.work.decl.name.text {}
      let exprs := row.exprs.fold (fun acc site info =>
        acc.insert site (info.1,match replacements[site]? with | some name => some (.procedure name) | none => info.2)) {}
      let calls := row.calls.filter (!templates.contains ·)
      let calls := replacements.fold (fun cs _ name => if cs.contains name then cs else cs.push name) calls
      let f ← finish {row with exprs,calls}
      functions := functions.push {f with templateOrigin := origins[f.decl.name.text]?}
    return (functions,Std.HashSet.ofList origins.keys)
  let ((functions,instances),_) ← Pass.finish run checker.problem
  let checked ← assemble env functions
  Templates.checkPure checked.types checked.functions instances
  Templates.checkPublicPure checked.types checked.functions templates publicNames
  let mut numericSchemes : Array NumericScheme := #[]
  for (name,template) in templates do
    if publicNames.contains name then
      numericSchemes := numericSchemes.push {path := template.path,decl := template.decl,calls := ← Templates.calls env template}
  return {checked with numericSchemes}

def checkProgram (sources : Array (String × ParsedModule)) (imports : TypeEnv := {}) : Except String CheckedModule := do
  checkPrepared sources (← environment sources imports)

def check (path : String) (m : ParsedModule) (imports : TypeEnv := {}) :=
  checkProgram #[(path,m)] imports

end Vive.Surface.Elaboration
