-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Names
import Vive.Compiler.Diagnostic
import Vive.Frontend

namespace Vive.Core.Declarations

private def combine (roots : List String) (input : Source.Files) : Result Source.FileExports := do
  match roots with
  | [] => return {}
  | root :: rest =>
    let mut out := input.exports.getD root {}
    for path in rest do
      let next := input.exports.getD path {}
      for (old,added) in [(out.callableNames,next.callableNames),(out.nominals,next.nominals)] do
        for (label,key) in added do
          if old[label]?.any (· != key) then
            throw s!"ambiguous public name '{label}' in {path}. Re-export one declaration with 'as'."
      out := out.merge next
    return out

/-- Project the host-visible declarations of the linked source. -/
def ofFiles (input : Vive.Source.Files) (callerOrigin : Option String := none)
    (roots : List String := input.texts.head?.toList.map Prod.fst) : Result Interface := do
  let report := Compiler.Diagnostic.file input
  let parsed ← (Vive.Frontend.fromFiles input).mapError report
  let members ← match callerOrigin with
    | none => combine roots input
    | some origin => pure (input.names.getD origin {}).toFileExports
  let labels := if input.frameImports.isEmpty then none else some (input.callableLabels members)
  let interface ← (ofProgram parsed.program callerOrigin labels).mapError report
  let interface := {interface with byteLayouts := parsed.byteLayouts}
  return if input.names.isEmpty then interface else interface.nameTypes members input.publicCalls.typeScope

/-- Project supplied module texts without reading the filesystem. -/
def ofSource (sources : Vive.Source.Texts) (callerOrigin : Option String := none) : Result Interface :=
  ofFiles {texts := sources} callerOrigin

end Vive.Core.Declarations
