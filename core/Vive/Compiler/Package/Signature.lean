-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Scope
import Vive.Surface.Package.Signature
import Vive.Surface.Driver.FrameSignature

namespace Vive.Compiler.Package
open scoped TreeCodec
open Lean Core

/-- Logical APIs are read from the normally admitted root package header. -/
structure SignatureRequest where
  identity : String
  logical : Json
  entry : Option String := none
  templates : Option Surface.Package.Templates := none
  frames : Option (Array Source.Declaration) := none
  valueSites : Option (List (String × Source.Line)) := none
  deriving FromJson

/-- Use published source names for physical members. Logical functions and
    required schemes already have their own signatures and visibility rules. -/
private def SignatureRequest.frameInfos (r : SignatureRequest) (modules : List Surface.Package.Interface) :
    Result (Array Surface.Driver.SignatureInfo) := do
  let frames := r.frames.getD #[]
  if frames.isEmpty then return #[]
  let scope := Surface.Package.signatureScope r.identity modules
  let own := modules.filter (·.package == r.identity)
  let mut names : Std.HashMap String (String × String × Surface.Frame.TypeNames) := {}
  for m in own do
    if m.core.isEmpty then continue
    let types := Surface.Package.frameTypeNames scope m
    let qualifier := Identifier.short m.name
    for (name,symbol) in m.core do
      if m.frameOnly name then
        names := names.insert symbol (m.name ++ "." ++ name,qualifier ++ "." ++ name,types)
  let mut infos := #[]
  for d in frames do
    if d.isPrivate || d.emptyValue?.isSome then continue
    let some proc := d.procedure | continue
    let (symbol,call) ← Surface.Frame.Callable.ofProcedure d.header proc
    let direct := own.isEmpty || d.sourceName?.getD symbol == symbol
    let some (name,target,types) := if direct then some (symbol,symbol,{}) else names[symbol]? | continue
    unless r.entry.all (· == name) do continue
    let call := {call with frame := types.signature call.frame}
    let info := Surface.Driver.frameSignatureInfo {} target call
    infos := infos.push {info with name, scope := "package"}
  return infos

/-- An archive includes its dependencies. Report only this package's
    published templates, using the same spelling as a source query. -/
def SignatureRequest.report (r : SignatureRequest) : Result Json := do
  let published ← readTemplates (r.templates.getD [])
  let rows : Surface.Package.Templates := published.filterMap fun (key,f) => do
    guard (!f.assembly && f.file.startsWith (r.identity ++ "/"))
    let name ← Source.templateName? key f
    guard (r.entry.all (· == name))
    return (name,f)
  let modules ← Surface.Package.signatureModules r.logical
  let frames ← r.frameInfos modules
  let report ← if !rows.isEmpty && r.entry.isSome then
      Surface.Driver.signatureReport r.identity none frames
    else do
      let selection := if frames.isEmpty then r.entry else none
      let infos ← modules.foldlM (Surface.Package.appendSignatures r.identity selection) frames
      let sites := Std.HashMap.ofList (r.valueSites.getD [])
      let located := infos.map fun info =>
        match sites[info.name]? with
        | none => info
        | some site => {info with file := site.file.getD info.file, line := site.number, column := site.column}
      Surface.Driver.signatureReport r.identity r.entry located
  return Surface.Driver.withTemplates report rows (fun _ => "package")

end Vive.Compiler.Package
