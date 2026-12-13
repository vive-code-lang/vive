-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Names
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameInput

namespace Vive.Surface.Driver.FrameRequest
open Lean

/-- Index the checked graph once for an entire export group. Opaque fields
    contribute only the types a caller is allowed to inspect. -/
def reachableDomains (i : Input) (types : Frame.TypeNames) (whole : Bool) :
    List Core.Ty → List (String × Json) :=
  let edges := Std.HashMap.ofList <| i.checked.records.map fun r =>
    (r.name, (Core.Declarations.nominal i.checked.records none r).references)
  let scope := i.files.publicCalls.typeScope
  let exported := if whole then (i.files.exports.getD i.root.file.get! {}).nominals else {}
  let aliases := exported.labels
  let roots := exported.values
  let bodies := roots.filterMap fun key => (scope.alias? key).map Prod.snd
  fun args => Id.run do
    let reached := Source.Reachable.visit edges {} (roots ++ Core.Declarations.typeReferences (bodies ++ args))
    let mut domains := []
    for key in reached do
      let some (_, ty) := scope.alias? key | continue
      let info ← match ty with
        | .integer (.interval _ lo hi) => pure (json [("bounds", .arr #[integerJson lo, integerJson hi])])
        | .integer (.fixed _ rep) => pure (json [("storage", toJson rep.spelling)])
        | _ => continue
      for name in types.bindings.getD key key :: aliases key do
        domains := (name,info) :: domains
    return domains

end Vive.Surface.Driver.FrameRequest
