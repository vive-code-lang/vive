-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Declaration
import Vive.Core.ExclusiveSlices.Children

namespace Vive.Compiler
open Lean

/-- The host contract of a published worker, shared by file and package readers. -/
def providerFacts? (d : Core.Proc) : Option Json :=
  if !d.needsHost then none else some <| Json.mkObj [
    ("leaf",toJson d.nativeLeaf),("mode",toJson d.foreignMode),("call",toJson d.cCall?),
    ("callbackPrefix",toJson d.callbackPrefix),("effect",toJson d.providerEffect)]

/-- Input permissions distinguish paths to incoming resources. Other
    identities cannot match a grant and can include private allocation sites. -/
def bodyEffects (source : Core.Proc) (observed : Nat × List Core.Effects.Event) : List Json :=
  let frame := Core.ExclusiveSlices.Prefix.forWorker source observed.1
  observed.2.map fun e =>
    let id := match e.resource with | .input .. => frame.identity e.resource | _ => .unknown
    Json.mkObj [("label",toJson e.label),("resource",toJson id)]

end Vive.Compiler
