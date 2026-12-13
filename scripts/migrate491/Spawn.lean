-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Sources
import Vive.Core.Parallel.Site
import Vive.Core.Requirements.Structural

namespace Migration
open Vive.Core

/-- Launch authority flows to callers. Preserve refusal through tasks, borrowed
    host calls and frames with a settlement duty, including their callees. -/
def callSites (p : Checked) : List String × List String := Id.run do
  let roots := p.procs.filterMap fun q => if Parallel.hasGate q then some q.decl.name else none
  let duties := p.procs.filterMap fun q =>
    let borrowed := q.decl.args.any (·.ty.isBorrowed)
    let settlement := q.decl.slots.any fun s => (s.ty.dropParams p.records).isNone
    if borrowed || settlement then some q.decl.name else none
  if roots.isEmpty && duties.isEmpty then return ([],[])
  let methods := (CallPolicy.Methods.collect p.methods).2
  let (_,edges) := (CallPolicy.collect (fun _ s => pure s) p.procs () methods).toOption.get!
  let parents := (dependents edges roots).toOption.get!
  let refusals := (dependents (edges.map Prod.swap) (parents ++ duties)).toOption.get!
  let sites := fun (names : List String) =>
    let keep := Std.HashSet.ofList names
    p.procs.filterMap fun q => if keep.contains q.decl.name then some q.decl.location else none
  return (sites parents, sites refusals)

end Migration
