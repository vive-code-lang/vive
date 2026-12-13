-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Scope
import Vive.Compiler.Package.Promises
import Vive.Surface.Driver.FrameSignature

namespace Vive.Compiler.Package
open scoped TreeCodec
open Lean Core

/-- Checked frames selected from the root or a dependency that it reexports. -/
structure DeclarationRequest where
  identity : String
  logical : Json
  frames : List Source.Declaration
  entry : Option String := none
  deriving FromJson

structure ContractRequest extends DeclarationRequest where
  members : List Member
  slices : List SliceInterface
  deriving FromJson

def ContractRequest.report (r : ContractRequest) : Result Json := do
  let modules ← Surface.Package.signatureModules r.logical
  let publications := Promises.publish r.identity modules r.members r.frames r.slices
  Promises.describe publications (r.entry.map fun n => [n])

structure SignatureRequest extends DeclarationRequest where
  templates : Surface.Package.Templates
  templateBindings : Surface.Package.TemplateBindings
  hiddenTypes : Option (List (String × String)) := none
  issuer : Option String := none
  caseSlots : Option (List String) := none
  deriving FromJson

namespace SignatureRequest
open Surface.Package (ExportedName Interface)

def declarations (r : SignatureRequest) : Std.HashMap String (Source.Line × Source.Procedure) :=
  .ofList (r.frames.filterMap fun d => do
    guard (!d.isPrivate)
    let p ← d.procedure
    return (Source.Targets.name p.name,d.header,p))

/-- One defining header may appear under several public names. -/
def selected (r : SignatureRequest) (modules : List Interface) :
    List (ExportedName × Source.Line × Source.Procedure) :=
  let headers := r.declarations
  (Surface.Package.exportedNames r.identity modules).filterMap fun e => do
    guard (r.entry.all (· == e.name))
    return (e,← headers[e.symbol]?)

/-- Source names remain available for a role with no public spelling. -/
def retainedNames (r : SignatureRequest) : Surface.Frame.TypeNames :=
  {bindings := .ofList (r.hiddenTypes.getD [])}

private def labels (m : Interface) : Surface.Driver.SignatureNames :=
  {owner? := some m.qualifiedName,visible := m.nominals}

def display (types : Surface.Frame.TypeNames) (e : ExportedName) (line : Source.Line)
    (p : Source.Procedure) : Result Surface.Driver.SignatureInfo := do
  let (_,call) ← Surface.Frame.Callable.ofProcedure line p
  let target := Surface.Driver.importTarget e.source.qualifiedName e.localName
  let info := Surface.Driver.frameSignatureInfo {} target call types (labels e.source)
  return {info with
    name := e.name, scope := "package", public_ := true
    callTemplates := ("import","import " ++ e.source.qualifiedName) :: info.calls}

def frameInfos (r : SignatureRequest) (modules : List Interface) : Result (List Surface.Driver.SignatureInfo) :=
  let scope := Surface.Package.signatureScope r.identity modules
  let entries := r.selected modules
  let sources := Std.HashMap.ofList (entries.map fun (e,_) => (e.source.origin,e.source))
  let retained := r.retainedNames
  let types := sources.map fun _ m => retained.insertMany (Surface.Package.frameTypeNames scope (some m))
  entries.mapM fun (e,line,p) => display types[e.source.origin]! e line p

def forms (r : SignatureRequest) (modules : List Interface) : Result (List Surface.Driver.TemplateInfo) := do
  let defs := Std.HashMap.ofList (← readTemplates r.templates)
  let bindings := Std.HashMap.ofList r.templateBindings
  let scope := Surface.Package.signatureScope r.identity modules
  let retained := Thunk.mk fun _ => r.retainedNames
  let types := scope.modules.map fun _ m => Thunk.mk fun _ => retained.get.insertMany (Surface.Package.frameTypeNames scope (some m))
  return (Surface.Package.exportedNames r.identity modules (·.exports.templates)).filterMap fun e => do
    let family ← defs[e.symbol]?
    guard (family.exported && !family.assembly)
    let label ← Source.templateName? e.localName family
    let name := {e with localName := label}.name
    guard (r.entry.all (· == name))
    let captures := Surface.Driver.templateCaptures family (bindings.getD family.file {}).nominals
    let types := if family.signature?.isNone && captures.isEmpty then {} else (types.getD e.source.origin (.pure {})).get
    return {name, family, types, captures, labels := labels e.source, scope := "package", imported? := some e.source.qualifiedName}

/-- An explicit local selector identifies the exact issuing file. -/
def worker? (r : SignatureRequest) (d : Source.Declaration) : Option (String × String × Source.Procedure) := do
  let p ← d.procedure
  let path ← (← r.issuer).dropPrefix? (r.identity ++ "/")
  let name := Identifier.short (d.sourceName?.getD (Source.Targets.name p.name))
  let selector := path.toString ++ "#" ++ name
  guard (r.entry == some selector)
  return (selector,name,p)

def localReport (r : SignatureRequest) : Result Json := do
  let modules ← Surface.Package.signatureModules r.logical
  let scope := Surface.Package.signatureScope r.identity modules
  let types := r.retainedNames.insertMany (Surface.Package.frameTypeNames scope)
  let mut infos := #[]
  for d in r.frames do
    let some (key,name,p) := r.worker? d | continue
    let (_,call) ← Surface.Frame.Callable.ofProcedure d.header p
    let info := Surface.Driver.frameSignatureInfo {} name call types
      {hasCase? := r.caseSlots.map fun names slot _ => names.contains slot.name}
    let public_ := modules.any fun m => m.package == r.identity && m.core.values.contains (Source.Targets.name p.name)
    infos := infos.push {info with name := key, scope := "local",public_}
  Surface.Driver.signatureReport r.identity r.entry infos

def report (r : SignatureRequest) : Result Json := do
  let modules ← Surface.Package.signatureModules r.logical
  let infos ← r.frameInfos modules
  let rows ← r.forms modules
  let response ← Surface.Driver.signatureReport r.identity (if rows.isEmpty then r.entry else none) infos.toArray
  Surface.Driver.withTemplates response rows

end SignatureRequest
end Vive.Compiler.Package
