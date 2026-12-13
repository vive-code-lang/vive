-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Source.LayoutQuery
import Vive.Compiler.Correspondence.Selection.Instances
import Vive.Compiler.Correspondence.Slices.Requests

/-! Recover each exclusive child's scalar window and its generated
    adapters from the original declarations, before specialization. -/
namespace Vive.Compiler.Correspondence.Slices
open Core

structure Projection where
  original? : Option Proc
  worker : Proc
  source : ExclusiveSlices.Authored
  scope : ProcedureScope
  request? : Option (Request source worker.name) := none
  imports : List SliceInterface := []

abbrev Index := Std.HashMap String Projection

/-- Only the naming and ABI rules of the source expansion are shared.
    A retained body is read again with its lexical observations. -/
def index (program : Program) (headers : List Proc := []) (slices : List SliceInterface := [])
    (identity := "") (templates : Std.HashSet String := {}) : Result Index := do
  let sources ← program.procs.mapM ValueInputs.expand
  let (p,workers,some authored,_) ← ExclusiveSlices.lower {program with procs := sources}
    headers slices identity true templates | return {}
  let scope ← (← ProcedureScope.bind p.procs (!identity.isEmpty)).addImports headers
  let requests := requests program.records authored
  let mut publics := scope.publics
  let mut result := {}
  for w in workers do
    let target ← scope.resolve w.origin w.name
    publics := publics.insert w.name target
  for (alias,target) in authored.importedNames do
    if let some d := headers.find? (·.name == target) then publics := publics.insert alias d
  let scope := {scope with publics}
  for w in workers do
    let target ← scope.resolve w.origin w.name
    result := result.insert target.name ⟨none,w,authored,scope,requests.get? w.name,slices⟩
  for d in sources do
    if (ExclusiveSlices.children d).isEmpty &&
        !d.body.any (fun l => ["split.call","ranges.call","edit.call","buffer.repeat"].contains (l.words.headD "")) then continue
    let raw ← authored.scope.resolve d.origin d.name
    let some (origin,spelling) := authored.targets[raw.name]? | throw s!"missing slice declaration '{raw.name}'"
    let target ← scope.resolve origin spelling
    result := result.insert target.name ⟨some d,{target with name := spelling},authored,scope,none,slices⟩
  return result

/-- Resolve the authored identity before replacing an exclusive parameter
    with the worker's physical window. -/
def Projection.resolve (p : Projection) (name : String) (issuer : Option String := none) : Option String :=
  (p.source.scope.resolveAt p.worker.layoutSite issuer name).toOption.map Proc.name

def Projection.worker? (p : Projection) (name : String) : Option Proc := do
  if let some (file,key) := p.source.targets[name]? then
    return ← (p.scope.resolve file key).toOption
  let e ← p.imports.find? (·.source.name == name)
  let worker ← e.entries.lookup ""
  p.scope.procs.find? (·.name == worker)

def Projection.entry? (p : Projection) (name : String) :=
  (p.worker? name).map Proc.name

/-- Replay starts before lowering. Restore the token and exact issuer
    for a private identity selected by the lexical reader. -/
private def Projection.authored (p : Projection) (line : Line) : Line := Id.run do
  let op :: name :: args := line.words | return line
  unless ["call","edit.call","split.call","ranges.call"].contains op do return line
  if p.source.scope.publics.contains name then return line
  let some d := p.source.scope.procs.find? (·.name == name) | return line
  let name := d.name.takeWhile (· != '@')
  let content := match line.content with
    | .invoke c => .invoke {c with target := name}
    | _ => Vive.Source.Instruction.ofWords (op :: name :: args)
  return {line with content, issuedIn := some d.origin}

def Projection.specialize (p : Projection) (types : List Ty) :=
  Selection.decl p.worker ⟨p.worker.name,types⟩ p.worker.name

/-- Preserve symbolic labels at the start and end of every recorded
    expression when the child frame is expanded. Bind each generated
    call in its defining module before selecting concrete type arguments. -/
def Projection.expand (p : Projection) (types : List Ty) (name : String) (body : Option Proc) :
    Result Proc := do
  let d ← match body,p.original? with
    | none,none => pure p.worker
    | some d,some orig => do
      let some replay := p.source.replay? | throw "missing child frame bindings"
      let group ← replay {d with
        name := orig.name, params := orig.params, isMethod := orig.isMethod
        body := d.body.map p.authored}
      let some d := group.find? (·.name == p.worker.name) | throw "missing exclusive worker"
      pure d
    | _,_ => throw "missing exclusive worker source"
  let lines ← d.body.mapM fun line => do
    let instantiate := fun ts : List Ty => ts.map (·.subst (d.params.zip types))
    if (Vive.Source.LayoutQuery.fromOp? (line.words.headD "")).isSome then
      return {line with resolvedCall := line.resolvedCall.map instantiate}
    let "call" :: target :: args := line.words | return line
    let callee ← p.scope.resolveAt d.layoutSite line.issuedIn (Vive.Source.Targets.name target)
    let ts := instantiate (line.resolvedCall.getD [])
    return {line with issuedIn := none, content := .ofWords ("call" :: callee.name :: args),resolvedCall := some ts}
  return Selection.decl {d with body := lines} ⟨d.name,types⟩ name

end Vive.Compiler.Correspondence.Slices
