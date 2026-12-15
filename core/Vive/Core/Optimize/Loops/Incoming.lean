-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Difference.Plan
import Vive.Core.Optimize.Inputs
import Vive.Core.Optimize.Loops.Incoming.Certificate

namespace Vive.Core.Loops
namespace Incoming

def floors (p : CheckedProc) : GapPlan.Plan p :=
  let uses := Analysis.Indexed.flatMapArray p.code fun pc ins => match ins with
    | .step (.call _ _ _ ws) .. => ws.filterMap fun w => match w.count with
      | .reg j => some (GapPlan.Demand.mk pc (.word j) .zero 1)
      | .lit _ => none
    | _ => []
  GapPlan.analyze p uses.toArray

/-- Remove a failed candidate and the positions forwarded from it.
    Independent workers keep their own evidence. -/
private def reduce (graph : Checked) (root : String) (inputs : InputPlan) (proposed : ExtentIndex) :
    ExtentIndex := Id.run do
  let entries := Std.HashSet.ofList (graph.openEntries root)
  let mut needs : Std.HashMap FormalPlan.Edge (List FormalPlan.Edge) := {}
  for (name,row) in proposed do
    unless entries.contains name do
      for (slot,_) in row do
        if (inputs.getD name []).contains slot then needs := needs.insert (name,slot) []
  for p in graph.procs do
    let name := p.decl.name
    let minima := Thunk.mk fun _ => observed p (inputs.getD name [])
    let bounds := Thunk.mk fun _ => floors p
    for h : pc in [:p.code.size] do
      let .step (.call callee _ args windows) .. := p.code[pc] | continue
      for (i,size) in proposed.getD callee [] do
        let key := (callee,i)
        let some prior := needs[key]? | continue
        let candidate := basis minima bounds pc args windows i size
        if !candidate.holds (proposed.getD name []) size then needs := needs.erase key
        else if let .forwarded view := candidate then
          needs := needs.insert key ((name,view) :: prior)
  let rules := proposed.toList.map fun (name,row) =>
    (name,row.filterMap fun (i,_) => (needs[(name,i)]?).map (i,·))
  let verified := FormalPlan.index (FormalPlan.solve rules)
  return proposed.map fun name row => row.filter fun (i,_) => (verified.getD name []).contains i

end Incoming

/-- A closed proposal needs no dependency graph. A partial solution
    goes through the same final call-site check before anyone uses it. -/
def validateExtents (graph : Checked) (root : String) (inputs : InputPlan) (proposed : ExtentIndex) :=
  if proposed.isEmpty then {} else
  if Incoming.closed graph root inputs proposed Incoming.floors then proposed else
  let subset := Incoming.reduce graph root inputs proposed
  if Incoming.closed graph root inputs subset Incoming.floors then subset else {}

theorem validated_extents (graph : Checked) (root : String) (inputs : InputPlan) (proposed : ExtentIndex) :
    Incoming.closed graph root inputs (validateExtents graph root inputs proposed) Incoming.floors := by
  simp only [validateExtents]
  split
  · exact Incoming.closed_empty ..
  split
  · assumption
  split
  · assumption
  · exact Incoming.closed_empty ..

end Vive.Core.Loops
