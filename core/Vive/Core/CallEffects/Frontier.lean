-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Analysis.Tables
import Vive.Analysis.Worklist
import Vive.Core.Instantiation.Selection
import Vive.Core.TypeBindings

namespace Vive.Core.CallPolicy

private structure Region where
  seen : Std.HashSet String := {}
  callers : Std.HashMap String (List (String × TypeBindings.Env)) := {}
  choices : List (String × ProcInstance) := []

/-- Traverse ordinary bodies by name. At a dispatch boundary, pull just
    that request back through each caller's substitution. In particular,
    rotating twelve arguments on the way to two unrelated unary choices
    produces at most twelve projections per choice, not 12! instances. -/
def dispatchFrontier (methods : MethodLookup) (root : ProcInstance)
    (params : String → List String) (calls : String → Result (List (String × List Ty))) :
    Result (List ProcInstance) := do
  let region ← Analysis.Worklist.run [root.name] ({} : Region) fun name rest g => do
    if g.seen.contains name then return (rest,g)
    let mut pending := rest
    let mut callers := g.callers
    let mut choices := g.choices
    for (n,ts) in ← calls name do
      if (methods.lookup n).isSome then
        choices := (name,⟨n,ts⟩) :: choices
      else
        callers := Analysis.prependRow callers (n,name,(params n).zip ts)
        pending := n :: pending
    return (pending,⟨g.seen.insert name,callers,choices⟩)
  let env := (params root.name).zip root.types
  let liftCall : String × ProcInstance → Result (List (String × ProcInstance)) := fun (owner,site) =>
    .ok <| (region.callers[owner]?.getD []).map fun (caller,bindings) =>
      (caller,ProcInstance.subst site bindings)
  Analysis.Reachable.collectFromRoots region.choices id liftCall fun (owner,site) =>
    if owner == root.name then [site.subst env] else []

end Vive.Core.CallPolicy
