-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Driver.ScalarSignature

namespace Vive.Surface.Driver
open Lean Frame

/-- Several generated workers can point to one value declaration, including
    a private name from a dependency. Expose only its lexical spellings. -/
private def valueSites (p : Frontend) : Std.HashSet (String × Nat × Nat) := Id.run do
  let mut sites := {}
  for unit in p.graph.modules do
    for d in unit.parsed.declarations do
      let .function fn := d.value | continue
      if fn.body matches .framed .. then continue
      sites := sites.insert (unit.path,d.name.line,d.name.column)
  return sites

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

/-- A module can export one procedure under several source qualifiers.
    Its linker symbol is not an additional authored spelling. -/
private def linkedNames (files : Source.Files) : Std.HashSet String := Id.run do
  let mut out := {}
  for (path,names) in files.names do
    let some unit := files.declaredModule? path | continue
    for d in unit.declarations do
      let some p := d.procedure | continue
      let name := Source.Targets.name p.name
      let symbol := names.symbol name
      if symbol != name then out := out.insert symbol
  return out

private def fileSignatures (files : Source.Files) (only : Option String) (frontend? : Option Frontend) :
    Except String Json := do
  let (path,_) :: _ := files.texts | throw "missing entry module"
  let env ← files.authoringScope path
  let scope := env.calls
  let imports := env.templates
  let groups := env.inputTemplates
  let forms := visibleTemplates imports path only ++ visibleTemplates groups path (only.map Logical.publicKey)
  let values := (frontend?.map fun p => scalarSignatureInfos {toFrontend := p} only).getD #[]
  let sites := Thunk.mk fun _ => (frontend?.map valueSites).getD {}
  let linked := Thunk.mk fun _ => linkedNames files
  let lowered := fun name (c : Callable) =>
    sites.get.contains (c.origin.file.getD path,c.origin.number,c.origin.column) ||
    (!scope.own.contains name && linked.get.contains name)
  let infos ← match only with
    | none => pure <| scope.toList.toArray.filterMap fun (name,c) =>
        if lowered name c then none else some (frameSignatureInfo scope name c)
    | some target => do
      if !values.isEmpty then pure #[]
      else if let some c ← scope.lookup target then
        pure (if lowered (Source.Targets.name target) c then #[] else #[frameSignatureInfo scope target c])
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

def mixedSignatures (path text : String) (r : Json) : IO Json := do
  let (files,values?) ← FrameRequest.capture path text r
  IO.ofExcept (fileSignatures files (string? r "entry") values?)

end Vive.Surface.Driver
