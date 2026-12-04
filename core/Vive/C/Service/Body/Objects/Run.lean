-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Calls

namespace Vive.C.Service.Body.Objects

private def invoke (a : Active) (code : Storage.Block) (allow : Bool) : Option Status := do
  let (next,w) ← code.run (context allow a.frame) a.world
  match next with
  | .label label => return a.jump w label
  | .result n => return ret {a with world := w} n

def run (a : Active) (code : Storage.Block) : Effect (Option Status) :=
  if code.calls (fun name => (resize? name).isSome) then .allocate none (invoke a code)
  else .fixed (invoke a code true)

end Vive.C.Service.Body.Objects
