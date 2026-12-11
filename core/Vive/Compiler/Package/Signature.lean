-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Load
import Vive.Surface.Package.Signature
import Vive.Surface.Driver.FrameSignature

namespace Vive.Compiler.Package
open Lean Core

/-- Logical APIs are read from the normally admitted root package header. -/
structure SignatureRequest where
  identity : String
  logical : Json
  entry : Option String := none
  templates : Option Surface.Package.Templates := none
  frames : Option (Array Source.Declaration) := none
  deriving FromJson

/-- Use published source names for physical members. Logical functions and
    required schemes already have their own signatures and visibility rules. -/
private def SignatureRequest.frameInfos (r : SignatureRequest) (modules : List Surface.Package.Interface) :
    Result (Array Surface.Driver.SignatureInfo) := do
  let own := modules.filter (·.package == r.identity)
  let mut names : Std.HashMap String String := {}
  for m in own do
    for (name,symbol) in m.core do
      if !m.members.contains name && !m.schemes.contains name && !m.privateFinalizers.contains name then
        names := names.insert symbol (m.name ++ "." ++ name)
  let mut infos := #[]
  for d in r.frames.getD #[] do
    if d.isPrivate then continue
    let some proc := d.procedure | continue
    let some name := if own.isEmpty then some proc.name else names[proc.name]? | continue
    unless r.entry.all (· == name) do continue
    let (_,call) ← Surface.Frame.Callable.ofProcedure d.header proc
    let info := Surface.Driver.frameSignatureInfo {} name call
    infos := infos.push {info with scope := "package"}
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
  let report ← if !rows.isEmpty && r.entry.isSome then
      Surface.Driver.signatureReport r.identity none #[]
    else do
      let frames ← r.frameInfos modules
      let selection := if frames.isEmpty then r.entry else none
      let infos ← modules.foldlM (Surface.Package.appendSignatures r.identity selection) frames
      Surface.Driver.signatureReport r.identity r.entry infos
  return Surface.Driver.withTemplates report rows (fun _ => "package")

end Vive.Compiler.Package
