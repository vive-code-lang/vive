-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Provider.Model

namespace Vive.Surface.Provider

open Lean (Json)

/-- The command-line file loader uses the normal Source profile. Explicit saved
    projections can request the historical scalar control and opt into individual bindings. -/
def Access.ofFlags (opts : Json) : Access := Id.run do
  let on := fun key => (opts.getObjValAs? Bool key).toOption.getD false
  return {outcomes := on "experimentalWordOutcomes", bytes := on "sourceByteBindings" || on "experimentalByteViews",
          mutableBytes := on "sourceByteBindings", spans := on "sourceSpanBindings", hosts := on "sourceHostBindings"}

def Access.ofJson (opts : Json) : Access :=
  if opts == .null then {} else .ofFlags opts

end Vive.Surface.Provider
