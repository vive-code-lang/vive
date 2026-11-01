-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.LowLevel
import Vive.Compiler.Program
import Vive.Frame.WordGraph

namespace Vive.Compiler.Scheduler

private def model (v : Frame.WordGraph.View) : LowLevel.Procedure :=
  let blocks := v.code.toList.zipIdx.filterMap fun (op,pc) => op.map (pc, ·)
  let numbers := Std.HashMap.ofList ((blocks.map Prod.fst).zipIdx)
  ⟨v.entry,v.exits,blocks.map fun (_,op) => op.retarget (fun j => numbers[j]!)⟩

/-- Project the checked procedures into the scheduler's formal machine. -/
def certify (graph : Values.Checked) : Option LowLevel.Checked := do
  let views ← Frame.WordGraph.ofChecked graph
  let symbols := graph.procs.toArray.map fun q =>
    {name := q.decl.name, origin := q.decl.origin, isPrivate := q.decl.isPrivate,
     slots := q.decl.args.map (fun s => ⟨s.name,s.brand.map fun b => (b.frame,b.index)⟩) : FrameCalls.Proc}
  (LowLevel.certify symbols (graph.procs.toArray.map (·.decl.cold)) (views.map model)).toOption

end Vive.Compiler.Scheduler
