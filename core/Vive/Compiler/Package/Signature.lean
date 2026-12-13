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

def display (types : Surface.Frame.TypeNames) (e : ExportedName) (line : Source.Line)
    (p : Source.Procedure) : Result Surface.Driver.SignatureInfo := do
  let (_,call) ← Surface.Frame.Callable.ofProcedure line p
  let target := Surface.Driver.importTarget e.source.qualifiedName e.localName
  let info := Surface.Driver.frameSignatureInfo {} target call types
  return {info with
    name := e.name, scope := "package", public_ := true
    callTemplates := ("import","import " ++ e.source.qualifiedName) :: info.calls}

def frameInfos (r : SignatureRequest) (modules : List Interface) : Result (List Surface.Driver.SignatureInfo) :=
  let scope := Surface.Package.signatureScope r.identity modules
  let entries := r.selected modules
  let sources := Std.HashMap.ofList (entries.map fun (e,_) => (e.source.origin,e.source))
  let types := sources.map fun _ m => Surface.Package.frameTypeNames scope (some m)
  entries.mapM fun (e,line,p) => display types[e.source.origin]! e line p

def forms (r : SignatureRequest) (modules : List Interface) : Result (List Surface.Driver.TemplateInfo) := do
  let defs := Std.HashMap.ofList (← readTemplates r.templates)
  let bindings := Std.HashMap.ofList r.templateBindings
  let scope := Surface.Package.signatureScope r.identity modules
  let types := scope.modules.map fun _ m => Thunk.mk fun _ => Surface.Package.frameTypeNames scope (some m)
  return (Surface.Package.exportedNames r.identity modules (·.exports.templates)).filterMap fun e => do
    let family ← defs[e.symbol]?
    guard (family.exported && !family.assembly)
    let label ← Source.templateName? e.localName family
    let name := {e with localName := label}.name
    guard (r.entry.all (· == name))
    let captures := Surface.Driver.templateCaptures family (bindings.getD family.file {}).nominals
    let types := if family.inputs?.isNone && captures.isEmpty then {} else (types.getD e.source.origin (.pure {})).get
    return {name, family, types, captures, scope := "package", imported? := some e.source.qualifiedName}

def report (r : SignatureRequest) : Result Json := do
  let modules ← Surface.Package.signatureModules r.logical
  let infos ← r.frameInfos modules
  let rows ← r.forms modules
  let response ← Surface.Driver.signatureReport r.identity (if rows.isEmpty then r.entry else none) infos.toArray
  return Surface.Driver.withTemplates response rows

end SignatureRequest
end Vive.Compiler.Package
