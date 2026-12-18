-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Indexed
import Vive.Core.Check

namespace Vive.Core.Admission

/-- The selected call list of a checked application can diverge from its
    generic declaration. Keep only live redirects and paths to them. -/
def Selection.routes (selected : Selection) (p : Checked) (roots : List String) :
    Result (List (String × String × List String)) := do
  if p.methods.isEmpty then return []
  let named := AdmissionInstances.nameInstances p selected.initial
  let aliases := Std.HashMap.ofList (named.map fun (app,n) => (n,app.name))
  let source := fun n => aliases.getD n n
  let graph ← match selected.graph? with
    | some graph => pure graph
    | none => do
      let (graph,_,_) ← AdmissionInstances.prepare p selected.initial (p.procs.map (·.decl))
      pure graph
  let actual := graph.proceduresByName
  let written := p.proceduresByName
  let children := fun (q : CheckedProc) => q.callSites.map (·.map Prod.fst)
  let reached ← Analysis.Reachable.reachableFromRoots roots fun n => do
    return (← children actual[n]!).filter aliases.contains
  let mut rows := []
  let mut parents : Std.HashMap String (List String) := {}
  let mut changed := []
  for n in reached do
    let body := source n
    let calls ← children actual[n]!
    rows := (n,body,calls) :: rows
    unless calls.map source == (← children written[body]!) do changed := n :: changed
    for callee in calls do
      if aliases.contains callee then
        parents := parents.insert callee (n :: parents.getD callee [])
  let live := Analysis.Reachable.visit parents {} changed
  let target := fun n => if live.contains n then n else source n
  return rows.reverse.filterMap fun (n,body,calls) =>
    if live.contains n then some (n,body,calls.map target) else none

end Vive.Core.Admission
