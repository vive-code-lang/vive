-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Scope
import Vive.Compiler.Package.Promises.Declarations
import Vive.Surface.Driver.FrameSignature

namespace Vive.Compiler.Package
open scoped TreeCodec
open Lean Core

/-- Checked frames selected from the root or a dependency that it reexports. -/
structure DeclarationRequest where
  identity : String
  logical : Json
  templates : Surface.Package.Templates
  templateBindings : Surface.Package.TemplateBindings
  entry : Option String := none
  deriving FromJson

structure ContractRequest extends DeclarationRequest where
  units : List Unit
  /-- Distinct checked slot types across public workers in the admitted graph. -/
  publicSlots : List Ty
  deriving FromJson

def ContractRequest.report (r : ContractRequest) : Result Json := do
  let modules ← Surface.Package.signatureModules r.logical
  let (published,shapes) := Promises.published r.identity modules r.units r.templates r.templateBindings
    (publicSlots := r.publicSlots)
  Promises.describe published (r.entry.map fun n => [n]) shapes

structure SignatureRequest extends DeclarationRequest where
  headers : List (List (String × String) × List Source.Declaration)
  hiddenTypes : Option (List (String × String)) := none
  issuer : Option String := none
  caseSlots : Option (List String) := none
  loanRoots : Option (List (String × List (String × String))) := none
  deriving FromJson

namespace SignatureRequest
open Surface.Package (ExportedName Interface)

structure Header where
  names : Std.HashMap String String
  line : Source.Line
  procedure : Source.Procedure
  lenders? : Option Source.Symbols := none

/-- Transparent types retain their public spelling. Use the checked worker's
    loans and the defining header's labels, even for a renamed implementation. -/
private def lenders? (loans : Std.HashMap String (List (String × String)))
    (key : String) (d : Source.Declaration) : Option Source.Symbols := do
  let roots ← loans[key]?
  let names := Std.HashMap.ofList d.sourceSlots
  return Analysis.toMap roots fun (slot,root) => (names.getD slot slot,names.getD root root)

def declarations (r : SignatureRequest) : Std.HashMap String Header :=
  let loans := Std.HashMap.ofList (r.loanRoots.getD [])
  .ofList (r.headers.flatMap fun (bindings,rows) =>
    let names := Std.HashMap.ofList bindings
    rows.filterMap fun d => do
      guard (!d.isPrivate)
      let p ← d.procedure
      let key := Source.Targets.name p.name
      return (key,⟨names,d.header,p,lenders? loans key d⟩))

/-- One defining header may appear under several public names. -/
def selected (r : SignatureRequest) (modules : List Interface) :
    List (ExportedName × Header) :=
  let headers := r.declarations
  (Surface.Package.exportedNames r.identity modules).filterMap fun e => do
    guard (r.entry.all (· == e.name))
    return (e,← headers[e.symbol]?)

/-- Source names remain available for a role with no public spelling. -/
def retainedNames (r : SignatureRequest) : Surface.Frame.TypeNames :=
  {bindings := .ofList (r.hiddenTypes.getD [])}

private def labels (m : Interface) : Surface.Driver.SignatureNames :=
  {owner? := some m.qualifiedName,visible := m.nominals}

def display (types : Surface.Frame.TypeNames) (e : ExportedName) (h : Header) :
    Result Surface.Driver.SignatureInfo := do
  let p := h.procedure
  let (_,call) ← Surface.Frame.Callable.ofProcedure h.line {p with frame := p.frame.bindFrames h.names}
  let qualify := Surface.Driver.importTarget e.source.qualifiedName
  let info := Surface.Driver.frameSignatureInfo {} (qualify e.localName) call types (labels e.source) qualify h.lenders?
  return {info with
    name := e.name, scope := "package", public_ := true
    callTemplates := ("import",Surface.Driver.importText e.source.qualifiedName) :: info.calls}

structure DisplayTypes where
  shared : Surface.Frame.TypeNames
  owners : Std.HashMap String (Thunk Surface.Frame.TypeNames)

def DisplayTypes.lookup (types : DisplayTypes) (m : Interface) :=
  types.owners[m.origin]?.elim types.shared (·.get)

/-- All publishing modules see the same qualified names. Their own
    public aliases override those names for both workers and templates. -/
def displayTypes (r : SignatureRequest) (modules : List Interface) : Thunk DisplayTypes := Thunk.mk fun _ =>
  let shared := r.retainedNames.insertMany (Surface.Package.frameTypeNames modules (some r.identity))
  let owners := modules.filterMap fun m =>
    if m.package != r.identity || m.nominals.isEmpty then none else
      some (m.origin,Thunk.mk fun _ => shared.insertMany (Source.preferredNames m.nominals))
  ⟨shared,.ofList owners⟩

def frameInfos (r : SignatureRequest) (modules : List Interface) (types : Thunk DisplayTypes) :=
  (r.selected modules).mapM fun (e,h) => display (types.get.lookup e.source) e h

def forms (r : SignatureRequest) (modules : List Interface) (types : Thunk DisplayTypes) :
    Result (List Surface.Driver.TemplateInfo) := do
  let defs := Std.HashMap.ofList (← readTemplates r.templates)
  let bindings := Std.HashMap.ofList r.templateBindings
  return (Surface.Package.exportedNames r.identity modules (·.exports.templates)).filterMap fun e => do
    let family ← defs[e.symbol]?
    guard (family.exported && !family.assembly)
    let label ← Source.templateName? e.localName family
    let name := {e with localName := label}.name
    guard (r.entry.all (· == name))
    return {
      name, family, types := Thunk.mk fun _ => types.get.lookup e.source
      defining := (bindings.getD family.file {}).nominals, labels := labels e.source
      scope := "package", imported? := some e.source.qualifiedName }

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
  let types := r.retainedNames.insertMany (Surface.Package.frameTypeNames modules)
  let mut infos := #[]
  let loans := Std.HashMap.ofList (r.loanRoots.getD [])
  for d in r.headers.flatMap Prod.snd do
    let some (key,name,p) := r.worker? d | continue
    let (_,call) ← Surface.Frame.Callable.ofProcedure d.header p
    let info := Surface.Driver.frameSignatureInfo {} name call types
      {hasCase? := r.caseSlots.map fun names slot _ => names.contains slot.name}
      (lenders? := lenders? loans (d.sourceName?.getD (Source.Targets.name p.name)) d)
    let public_ := modules.any fun m => m.package == r.identity && m.core.values.contains (Source.Targets.name p.name)
    infos := infos.push {info with name := key, scope := "local",public_}
  Surface.Driver.signatureReport r.identity r.entry infos

def report (r : SignatureRequest) : Result Json := do
  let modules ← Surface.Package.signatureModules r.logical
  let types := r.displayTypes modules
  let infos ← r.frameInfos modules types
  let rows ← r.forms modules types
  let response ← Surface.Driver.signatureReport r.identity (if rows.isEmpty then r.entry else none) infos.toArray
  Surface.Driver.withTemplates response rows

end SignatureRequest
end Vive.Compiler.Package
