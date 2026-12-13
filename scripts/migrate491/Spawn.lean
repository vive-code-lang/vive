-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Sources
import Vive.Core.Parallel.Site

namespace Migration
open Vive.Core

/-- Launch authority flows to callers. A task or borrowed host call
    reports arithmetic failure by refusal, including in its callees. -/
def callSites (p : Checked) : List String × List String := Id.run do
  let roots := p.procs.filterMap fun q => if Parallel.hasGate q then some q.decl.name else none
  let hosts := p.procs.filterMap fun q =>
    if q.decl.args.any (·.ty.isBorrowed) then some q.decl.name else none
  if roots.isEmpty && hosts.isEmpty then return ([],[])
  let methods := (CallPolicy.Methods.collect p.methods).2
  let (_,edges) := (CallPolicy.collect (fun _ s => pure s) p.procs () methods).toOption.get!
  let parents := (dependents edges roots).toOption.get!
  let refusals := (dependents (edges.map Prod.swap) (parents ++ hosts)).toOption.get!
  let sites := fun (names : List String) =>
    let keep := Std.HashSet.ofList names
    p.procs.filterMap fun q => if keep.contains q.decl.name then some q.decl.location else none
  return (sites parents, sites refusals)

end Migration
