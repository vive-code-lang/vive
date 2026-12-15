-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Basic
import Vive.Compiler.Package.Codec.Provider.Export
import Vive.Core.ExclusiveSlices.Children

namespace Vive.Compiler
open Lean

/-- Canonicalize rows by their published JSON. -/
def Package.Promises.unique (items : List Json) : Json :=
  match items with
  | [] => .arr #[]
  | [j] => .arr #[j]
  | rows =>
    let keys := Std.TreeMap.ofList <| rows.map fun j => (j.compress,j)
    .arr (keys.toList.map Prod.snd).toArray

/-- The host contract of a published worker, shared by file and package readers. -/
def providerFacts? (d : Core.Proc) : Option Json :=
  if !d.needsHost then none else some <| Json.mkObj [
    ("leaf",toJson d.nativeLeaf),("mode",toJson d.foreignMode),("call",toJson d.cCall?),
    ("callbackPrefix",toJson d.callbackPrefix),("effect",toJson d.providerEffect)]

/-- Report owner permissions and mandatory reads up to the next selection. -/
def bodyReads (grants : List Core.OwnerRead) (requires : List (Option Nat))
    (checked : List Core.ConditionalRead) : List (String × Json) :=
  let indices := requires.mergeSort fun a b => compare a b != .gt
  (if grants.isEmpty then [] else [("bodyOwnerReads",toJson grants)]) ++
  (if indices.isEmpty then [] else [("bodyWithoutDestinations",toJson indices)]) ++
  (if checked.isEmpty then [] else
    let rows := checked.mergeSort fun a b => compare a b != .gt
    [("bodyConditionalReads",toJson rows)])

/-- Input permissions distinguish paths to incoming resources. Other
    identities cannot match a grant and can include private allocation sites. -/
def bodyEffects (source : Core.Proc) (observed : Nat × List Core.Effects.Event) : List Json :=
  let frame := Core.ExclusiveSlices.Prefix.forWorker source observed.1
  observed.2.map fun e =>
    let id := match e.resource with | .input .. => frame.identity e.resource | _ => .unknown
    Json.mkObj [("label",toJson e.label),("resource",toJson id)]

end Vive.Compiler
