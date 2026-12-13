-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json
import Vive.Core.Declarations.Names
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameInput

namespace Vive.Surface.Driver.FrameRequest
open Lean

/-- Index the checked graph once for an entire export group. Opaque fields
    contribute only the types a caller is allowed to inspect. -/
def reachableTypes (i : Input) (types : Frame.TypeNames) (whole : Bool) :
    List Core.Ty → List (String × Json) :=
  let declared := i.checked.records.map (Core.Declarations.nominal i.checked.records none)
  let edges := Std.HashMap.ofList <| declared.map fun r => (r.name, r.references)
  let scope := i.files.publicCalls.typeScope
  let exported := if whole then (i.files.exports.getD i.root.file.get! {}).nominals else {}
  let aliases := exported.labels
  let preferred := fun key => types.bindings.getD key key
  let spellings := fun key => preferred key :: (aliases key).erase (preferred key)
  let records := Std.HashMap.ofList <| declared.map fun r =>
    let render := Thunk.mk fun _ =>
      let named := r.nameTypes preferred
      (spellings r.name).map fun name =>
        (name, Core.Declarations.asJson integerJson (JsonOutput.encode {named with name}))
    (r.name,render)
  let roots := exported.values
  let bodies := roots.filterMap fun key => (scope.alias? key).map Prod.snd
  fun args => Id.run do
    let reached := Source.Reachable.visit edges {} (roots ++ Core.Declarations.typeReferences (bodies ++ args))
    let mut domains := []
    let mut nominals := #[]
    for key in reached do
      if let some r := records[key]? then
        for row in r.get do nominals := nominals.push row
      let some (_, ty) := scope.alias? key | continue
      let info ← match ty with
        | .integer (.interval _ lo hi) => pure (json [("bounds", .arr #[integerJson lo, integerJson hi])])
        | .integer (.fixed _ rep) => pure (json [("storage", toJson rep.spelling)])
        | _ => continue
      for name in spellings key do
        domains := (name,info) :: domains
    let fields := if domains.isEmpty then [] else [("domains",json domains)]
    if nominals.isEmpty then return fields
    let ordered := nominals.qsort fun a b => a.1 < b.1
    return ("nominals",.arr (ordered.map Prod.snd)) :: fields

end Vive.Surface.Driver.FrameRequest
