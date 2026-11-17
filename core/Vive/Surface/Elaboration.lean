-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Constants
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Elaboration.PrivateInputs
import Vive.Surface.Elaboration.Patterns
import Vive.Surface.Ownership.Model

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
          p.mode == .take && !w.decl.isPublic && (fn.body matches .statements _)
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
      if p.mode != .value then atSite p.name.toSite "S_RESOURCE" "access modes require an explicit owner or view type"
    params := params.push (p.name,← fresh ty,p.mode)
  let some res := fn.result | do
    if let some f := env.signatures[w.decl.name.text]? then return ⟨params,f.result⟩
    atSite w.decl.name.toSite "S_SIGNATURE" "an explicit return contract is required"
  let result := env.resolve res
  if result matches .view _ | .host _ then atSite w.decl.name.toSite "S_TYPE" "a borrowed descriptor cannot be returned"
  if let .result ok _ := result then
    if env.isResource ok && !nativeProvider then
      atSite w.decl.name.toSite "S_RESOURCE" "owner results require a private acquisition prototype"
  if (env.alternatives result).any (·.1 == w.decl.name.text) then
    atSite w.decl.name.toSite "S_DUPLICATE" s!"{w.decl.name.text} also names an alternative of {result}; rename the helper"
  return ⟨params,result⟩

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
      modify fun q => {q with signatures := q.signatures.insert n ⟨args,f.result⟩}

private def infer (w : Work) : Solve Inferred := do
  let f := (← get).signatures.get! w.decl.name.text
  modify fun q => {q with path := w.path,heads := w.heads,locals := {},scope := {},exprs := {},bindings := {},origins := {},
                          stored := {},synthetic := {},calls := {},inside := 0,result := f.result,task := false,hasPattern := false,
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
  let body := match w.function.body with | .statements xs => xs | _ => #[]
  let resolved ← liftM <| constants w.path q.env body row.stored exprs
  return {path := w.path,decl := w.decl,params := ps,result := sig.result,exprs := resolved,bindings,origins := row.origins,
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

private def prepare (work : Array Work) (env : TypeEnv) (externalNames : Std.HashSet String) : Except String BodyChecker := do
  let tags := env.sums.fold (fun s _ rows => rows.foldl (fun s row => s.insert row.1) s)
    (Std.HashSet.ofList ["Ok","Err"])
  return ⟨(← Pass.finish (signatures work) {env,tags,externalNames}).2⟩

private def workList (sources : Array (String × ParsedModule)) := Id.run do
  let mut work := #[]
  for (path,m) in sources do
    for d in m.declarations do
      if let .function f := d.value then work := work.push (⟨path,d,f,m.statementHeads⟩ : Work)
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
  return ⟨types,functions⟩

def checkPrepared (sources : Array (String × ParsedModule)) (env : TypeEnv) (externalNames : Std.HashSet String := {}) : Except String CheckedModule := do
  let work := workList sources
  let checker ← prepare work env externalNames
  let run := do
    privateInputs (work.map (·.decl))
    let rows ← work.mapM infer
    solveConstraints
    rows.mapM finish
  let (functions,_) ← Pass.finish run checker.problem
  assemble env functions

def checkProgram (sources : Array (String × ParsedModule)) (imports : TypeEnv := {}) : Except String CheckedModule := do
  checkPrepared sources (← environment sources imports)

def check (path : String) (m : ParsedModule) (imports : TypeEnv := {}) :=
  checkProgram #[(path,m)] imports

end Vive.Surface.Elaboration
