-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pipeline.Lower
import Vive.Surface.Package.ABI
import Vive.Surface.Package.Contracts
import Vive.Surface.Package.Files
import Vive.Surface.Package.Schemes

namespace Vive.Surface.Package

structure PhysicalMembers where
  signatures : Std.HashMap String Frame.Callable := {}
  layouts : Std.HashMap String ABI := {}

def PhysicalMembers.add (shared : Std.HashMap String FunctionType) (env : TypeEnv) (m : Interface) (out : PhysicalMembers) (n : String) : Result PhysicalMembers := do
  let member := m.members[n]!
  let key := memberName m.package m.name n
  let (path,site) := m.procedureSite n
  member.checkImplementation path shared[key]! env.signatures[key]? (env.residentInputs.getD key #[])
  let abi ← memberABI env m member
  let origin : Source.Line := ⟨site.line,["proc",n],some path,site.column⟩
  let (_,call) ← Frame.Callable.ofProcedure origin ⟨n,abi.layout.frame,false⟩
  return ⟨out.signatures.insert abi.layout.name call,out.layouts.insert abi.layout.name abi⟩

def PhysicalMembers.load (shared : Std.HashMap String FunctionType) (env : TypeEnv) (scope : Scope) : Result PhysicalMembers :=
  scope.modules.foldM (init := {}) fun out _ m => m.order.foldlM (add shared env m) out

def PhysicalMembers.frames (members : PhysicalMembers) (p : Pipeline) (symbol : CheckedFunction → String) :=
  let initial := p.layouts symbol (fun f => members.layouts.contains f.decl.name.text)
  members.layouts.fold (init := initial) fun map name abi => map.insert name abi.layout

def Inputs.adapters (inputs : Inputs) (p : Pipeline) :=
  let localSymbols := Std.HashSet.ofList (inputs.modules.toList.flatMap fun m =>
    m.order.toList.map (memberName m.package m.name ·))
  p.checked.functions.filter fun f => localSymbols.contains f.decl.name.text && p.providers.contains f.decl.name.text

/-- Source procedure names for package members, private locals and instances. -/
def sourceLabels (inputs : Inputs) (p : Pipeline) (symbol : CheckedFunction → String)
    (privateNames : Std.HashMap String (Std.HashMap String String)) := Id.run do
  let mut sourceNames := Std.HashMap.ofList <| inputs.scope.modules.toList.flatMap fun (_,m) =>
    (m.order.toList ++ m.schemes.toList.map Prod.fst).map fun n =>
      (memberName m.package m.name n, m.name ++ "." ++ n)
  for (_,locals) in privateNames do
    for (name,id) in locals do sourceNames := sourceNames.insert id name
  for f in p.checked.functions do
    if let some origin := f.templateOrigin then
      if let some name := sourceNames[origin.declaration]? then
        sourceNames := sourceNames.insert (symbol f) name
  return sourceNames

/-- Provider bindings are type-checked against the selected native declaration.
    Give an exported binding its own package worker that directly invokes that
    checked plan, including ownership and split-exit projection. -/
private def exportedBinding (f : CheckedFunction) : CheckedFunction := Id.run do
  let .function fn := f.decl.value | return f
  unless fn.body matches .provider .. do return f
  let target := f.decl.name
  let mut info := f.exprs.insert target.toSite.key {type := f.result,call := some (.procedure target.text)}
  let mut args := #[]
  for p in fn.params, (_,ty) in f.params do
    args := args.push (.name p.name)
    info := info.insert p.name.toSite.key {type := ty}
  let body := .statements #[.ret target.toSite (some (.call target args))]
  return {f with exprs := info,decl := {f.decl with value := .function {fn with body}}}

/-- Forward a checked acquisition directly into the caller's vacant
    anchored slot. It cannot be packed in a first-class Result. -/
private def exportedAcquisition (f : CheckedFunction) (l : ProcedureLayout)
    (p : Provider.CallPlan) (loan : Provider.ResidentPlan) : Source.Declaration :=
  let site := f.decl.name.toSite
  let actuals := p.formals.toList.zipIdx.map fun (_,i) =>
    if i == loan.output then l.outputs[0]! else l.inputs[p.inputs.idxOf i]![0]!
  let line := fun (args : List String) =>
    ({number := site.line, column := site.column, file := some f.path, content := .ofWords args} : Source.Line)
  l.declaration f.path site #[line (["call",p.callee] ++ actuals ++ ["?"]),line ["return","ok"]]

private def adapterGroups (p : Pipeline) (adapters : Array CheckedFunction) (frames : Std.HashMap String ProcedureLayout) :
    Result Pipeline.Declarations := do
  let mut wrappers : Std.HashMap String (Array Source.Declaration) := {}
  for f in adapters do
    let layout := frames[f.decl.name.text]!
    let plan := p.providers[f.decl.name.text]!
    let ds ← match plan.resident with
      | some loan => pure #[exportedAcquisition f layout plan loan]
      | none => lowerProcedureGroup f.path p.checked.types (exportedBinding f) layout frames p.providers
    wrappers := wrappers.alter f.path fun earlier => some (earlier.getD #[] ++ ds)
  return wrappers

/-- One checked numeric instance can serve several source units. Core
    looks up private procedures by file, so give each additional calling
    unit the same private declaration. Only public, self-contained schemes
    can have callers outside their defining unit. -/
private def instanceWorkers (files : SourcePaths) (required : RequiredUnits) (checked : CheckedModule)
    (frames : Std.HashMap String ProcedureLayout) (groups : Array (String × Array Source.Declaration))
    (wrappers : Pipeline.Declarations) : Pipeline.Declarations := Id.run do
  if required.names.isEmpty || files.localFiles.size < 2 then return wrappers
  let instances := checked.instances
  let mut callers : Std.HashMap String (Std.HashSet String) := {}
  for f in checked.functions do
    for callee in f.calls do
      let some origin := instances[callee]? | continue
      if required.names.contains origin.declaration then
        let symbol := frames[callee]!.name
        callers := callers.alter symbol fun users => some ((users.getD {}).insert f.path)
  let mut result := wrappers
  for (path,ds) in groups do
    for d in ds do
      let some users := d.procedure.bind (fun proc => callers[proc.name]?) | continue
      let owner := files.path? path
      for file in users do
        if some file != owner then
          result := result.alter file fun prior => some ((prior.getD #[]).push d)
  return result

def localBodies (p : Pipeline) (adapters : Array CheckedFunction) (targets : Std.HashMap String String) (providers : Provider.Plans) :=
  let adapterNames := Std.HashSet.ofList (adapters.toList.map (·.decl.name.text))
  let rest := p.checked.functions.filter fun f =>
    !adapterNames.contains f.decl.name.text && !targets.contains f.decl.name.text
  {p with providers,checked := {p.checked with functions := rest}}

structure Materialized extends CompiledFiles where
  index? : Option SourceIndex

def materialize (inputs : Inputs) (env : TypeEnv) (pipeline : Option Pipeline) (required : RequiredUnits)
    (privateNames : Std.HashMap String (Std.HashMap String String)) (targets : Std.HashMap String String)
    (members : PhysicalMembers) (sealed : Std.HashSet String) (retainSyntax : Bool) : Result Materialized := do
  let some p := pipeline | return {
    signatures := members.signatures
    index? := if retainSyntax then some {units := inputs.units,functions := #[],types := env} else none
  }
  let adapters := inputs.adapters p
  let mut providers := adapters.foldl (fun ps f => ps.erase f.decl.name.text) p.providers
  for (n,abi) in members.layouts do
    if let some producer := abi.producer then providers := providers.insert n producer
  let symbol := required.symbol inputs.consumer targets
  let names := sourceLabels inputs p symbol privateNames
  let frames := members.frames p symbol
  let index? := if retainSyntax then some {
    units := inputs.units,functions := p.checked.functions,types := env,
    layouts := frames,providers,ownership := p.ownership : SourceIndex} else none
  let wrappers ← adapterGroups p adapters frames
  let groups ← (localBodies p adapters targets providers).lowerUnits frames
  let sources := SourcePaths.ofFiles inputs.localSources
  let workers := instanceWorkers sources required p.checked frames groups wrappers
  let files ← CompiledFiles.collect sources workers names sealed members.signatures groups
  return ⟨files,index?⟩

end Vive.Surface.Package
