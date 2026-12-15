-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Sources
import Vive.Core.Parallel.Site

namespace Migration
open Vive.Core

/-- Report checked call edges and the callers that need launch authority. -/
def callSites (p : Checked) : List String × List (String × String) := Id.run do
  let roots := p.procs.filterMap fun q => if Parallel.hasGate q then some q.decl.name else none
  let methods := (CallPolicy.Methods.collect p.methods).2
  let (_,edges) := (CallPolicy.collect (fun _ s => pure s) p.procs () methods).toOption.get!
  let parents := (dependents edges roots).toOption.get!
  let keep := Std.HashSet.ofList parents
  let sites := p.procs.filterMap fun q => if keep.contains q.decl.name then some q.decl.location else none
  return (sites, edges)

end Migration
