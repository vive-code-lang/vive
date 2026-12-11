-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits.Session
import Vive.Compiler.Coverage

namespace Vive.Editor

def Project.Linked.evidence (p : Project.Linked) : Compiler.Coverage.Evidence :=
  .package (p.images.map (·.2.unit)) (p.images.filterMap (·.2.admitted))

namespace Edits
open Lean (Json toJson)

def Program.evidence (input : Program) : Compiler.Coverage.Evidence :=
  match input.admission with
  | .file _ files _ => .standalone (some (.of files))
  | .project linked => linked.evidence

private def reports (input : Program) (names : List String) : Json :=
  if names.isEmpty then Json.mkObj [] else
  let reader := Compiler.Coverage.entryReader input.checked input.evidence
  Json.mkObj <| names.map fun name =>
    match input.checked.procedure name >>= reader.read false with
    | .ok report => (name,toJson report)
    | .error message => (name,Json.mkObj [("unavailable",toJson message)])

def run : IO UInt32 := serve (some reports)

end Edits
end Vive.Editor
