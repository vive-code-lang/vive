-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pass.Recursion
import Vive.Surface.Elaboration.PrivateInputs
import Vive.Surface.Elaboration.Scheme

/-! Solve a module and instantiate the requested numeric helpers. -/

namespace Vive.Surface.Elaboration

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
  let origins := plan.origins.modify name fun origin =>
    {origin with requests := origin.requests.push ⟨request.functionName,request.path,request.site⟩}
  let target := plan.target.alter request.functionName fun found => some ((found.getD {}).insert request.site.key name)
  {plan with cursor := plan.cursor+1, origins, target}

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

def Inferred.addWorker (state : Std.HashSet String × Array String) (_ : Nat × Nat) (name : String) :=
  let (seen,calls) := state
  let (found,seen) := seen.containsThenInsert name
  (seen,if found then calls else calls.push name)

/-- Retain ordinary edges first, then each distinct worker in the order of the site map. -/
def Inferred.workerCalls (targets : SiteMap String) (calls : Array String) :=
  if targets.isEmpty then calls else
  (targets.fold Inferred.addWorker (Std.HashSet.ofList calls.toList,calls)).2

/-- Replace template calls at the same sites used by type inference. -/
def Inferred.specialize (row : Inferred) (templates : Std.HashMap String NumericTemplate)
    (replacements : SiteMap String) : Inferred :=
  let exprs := row.exprs.fold (fun acc site info =>
    acc.insert site (info.1,match replacements[site]? with | some name => some (.procedure name) | none => info.2)) {}
  let calls := Inferred.workerCalls replacements (row.calls.filter (!templates.contains ·))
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
