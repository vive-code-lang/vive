-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.AuthoredFrames
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Driver.ScalarSignature

namespace Vive.Surface.Driver
open Lean Frame

/-- The shared index includes the file's own definitions. They shadow imports
    during expansion. Let the usual lexical lookup choose among the rest. -/
private def visibleTemplates (scope : TemplateScope) (path : String) (only : Option String) :
    List (String × DeclarationFamily) :=
  let candidates := scope.published.candidates.get
  let names := if let some name := only then [name] else candidates.keys
  names.filterMap fun name => do
    let local? := (candidates.getD name []).find? (·.file == path)
    let f ← local? <|> scope.lookup? name
    guard (!f.assembly)
    return (← Source.templateName? name f,f)

private def fileSignatures (files : Source.Files) (only : Option String) (frontend? : Option Frontend) :
    Except String Json := do
  let (path,_) :: _ := files.texts | throw "missing entry module"
  let env ← files.authoringScope path
  let scope := env.calls
  let imports := env.templates
  let groups := env.inputTemplates
  let forms := visibleTemplates imports path only ++ visibleTemplates groups path (only.map Logical.publicKey)
  let values := (frontend?.map fun p => scalarSignatureInfos {toFrontend := p} only).getD #[]
  let authored := AuthoredFrames.ofFiles files frontend? path scope
  let types := sourceTypeNames scope
  let infos ← match only with
    | none => pure <| authored.entries.toArray.map fun (name,c) => frameSignatureInfo scope name c types
    | some target => do
      if !values.isEmpty then pure #[]
      else if let some c ← scope.lookup target then
        pure (if authored.visible (Source.Targets.name target) c then #[frameSignatureInfo scope target c types] else #[])
      else if !forms.isEmpty then pure #[]
      else if let some why := scope.privateReason? (Source.Targets.name target) then
        failAt path (Site.atPosition 1 1) "S_VISIBILITY" why
      else if (imports.published.providers target).length > 1 then
        failAt path (Site.atPosition 1 1) "S_SIGNATURE" (imports.unknown target)
      else if let some (.error issue) := env.inputs?.bind (·.lookup target) then
        failAt path (Site.atPosition 1 1) "S_SIGNATURE" issue
      else pure #[]
  let report ← signatureReport path (if forms.isEmpty then only else none) (infos ++ values)
  return withTemplates report forms fun f => if f.file == path then "local" else "imported"

def mixedSignatures (path : String) (source : FileInput) (r : Json) : IO Json := do
  let (files,values?,_) ← FrameRequest.capture path source r
  IO.ofExcept (fileSignatures files (string? r "entry") values?)

end Vive.Surface.Driver
