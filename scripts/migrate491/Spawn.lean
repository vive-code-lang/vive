-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Sources
import Vive.Core.Parallel.Site

namespace Migration
open Vive.Core

/-- Follow the draft's resolved calls, including callbacks and method bindings. -/
def spawn (p : Checked) : List String := Id.run do
  let roots := p.procs.filterMap fun q => if Parallel.hasGate q then some q.decl.name else none
  if roots.isEmpty then return []
  let methods := (CallPolicy.Methods.collect p.methods).2
  let (_,edges) := (CallPolicy.collect (fun _ s => pure s) p.procs () methods).toOption.get!
  let needed := Std.HashSet.ofList (dependents edges roots).toOption.get!
  return p.procs.filterMap fun q =>
    if needed.contains q.decl.name then some q.decl.location else none

end Migration
