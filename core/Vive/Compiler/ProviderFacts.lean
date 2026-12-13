-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Declaration

namespace Vive.Compiler
open Lean

/-- The host contract of a published worker, shared by file and package readers. -/
def providerFacts? (d : Core.Proc) : Option Json :=
  if !d.needsHost then none else some <| Json.mkObj [
    ("leaf",toJson d.nativeLeaf),("mode",toJson d.foreignMode),("call",toJson d.cCall?),
    ("callbackPrefix",toJson d.callbackPrefix),("effect",toJson d.providerEffect)]

end Vive.Compiler
