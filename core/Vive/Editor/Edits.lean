-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits.Session
import Vive.Compiler.Coverage

namespace Vive.Editor.Edits
open Lean (Json toJson)

def Program.evidence (input : Program) : Compiler.Coverage.Evidence :=
  match input.project? with
  | none => .standalone input.files?
  | some project =>
    let images := project.packages.toList.filterMap fun spec =>
      (project.images.get! spec.request.identity).toOption
    .package (images.map (·.unit)) (images.filterMap (·.admitted))

private def reports (input : Program) (names : List String) : Json :=
  let evidence := input.evidence
  Json.mkObj <| names.map fun name =>
    match Compiler.Coverage.report input.checked (some name) none evidence with
    | .ok report => (name,toJson report)
    | .error message => (name,Json.mkObj [("unavailable",toJson message)])

def run : IO UInt32 := serve (some reports)

end Vive.Editor.Edits
