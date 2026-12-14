-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Surface.Driver.AuthoredFrames
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.SignatureJson

namespace Vive.Surface.Driver
open Lean Frame

private def visibleTemplates (scope : TemplateScope) (only : Option String) :
    List (String × DeclarationFamily) :=
  let names := if let some name := only then [name] else scope.direct.keys
  names.filterMap fun name => do
    let f ← scope.lookup? name
    guard (!f.assembly)
    return (← Source.templateName? name f,f)

private def fileSignatures (files : Source.Files) (only : Option String) :
    Except String Json := do
  let (path,_) :: _ := files.texts | throw "missing entry module"
  let env ← files.authoringScope path
  let scope := env.calls
  let imports := env.templates
  let groups := env.inputTemplates
  let forms := visibleTemplates imports only ++ visibleTemplates groups (only.map Logical.publicKey)
  let authored := AuthoredFrames.ofFiles files scope
  let types := Core.deferredIndex fun _ => fileTypeNames files scope
  let labels : SignatureNames :=
    {owner? := some (FrameRequest.moduleName files path), visible := scope.nominals.bindings,
     qualified := Thunk.mk fun _ => files.hiddenTypeNames path
     hasCase? := some fun result tag => result.type.any fun ty =>
       (env.shapes.lookup? (Source.Targets.name (unanchored ty))).any fun shape => (shape.case? tag).isSome}
  let infos ← match only with
    | none => pure <| authored.entries.toArray.map fun (name,c) => frameSignatureInfo scope name c types.get labels
    | some target => do
      if let some c ← scope.lookup target then
        pure (if authored.visible (Source.Targets.name target) then #[frameSignatureInfo scope target c types.get labels] else #[])
      else if !forms.isEmpty then pure #[]
      else if let some why := scope.privateReason? (Source.Targets.name target) then
        failAt path (Site.atPosition 1 1) "S_VISIBILITY" why
      else if let some (.error issue) := env.inputs?.bind (·.lookup (none,target)) then
        failAt path (Site.atPosition 1 1) "S_SIGNATURE" issue
      else pure #[]
  let report ← signatureReport path (if forms.isEmpty then only else none) infos
  withTemplates report <| forms.map fun (name,family) =>
    {name, family, types, labels, scope := if family.file == path then "local" else "imported"
     defining := (files.names.getD family.file {}).nominals}

def signatures (req : FileRequest) : IO Json := do
  let (files,_) ← FrameRequest.capture req
  IO.ofExcept (fileSignatures files (← selectedEntry req.options))

end Vive.Surface.Driver
