-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Model.Scheduler
import Vive.Compiler.Load
import Vive.Frame.WordGraph

namespace Vive.Compiler.Scheduler

private def sourceBlocks (v : Frame.WordGraph.View) :=
  v.code.toList.zipIdx.filterMap fun (op,pc) => op.map (pc, ·)

private def model (v : Frame.WordGraph.View) : Model.Scheduler.Procedure :=
  let blocks := sourceBlocks v
  let numbers := Std.HashMap.ofList ((blocks.map Prod.fst).zipIdx)
  ⟨v.entry,v.exits,blocks.map fun (_,op) => op.retarget (fun j => numbers[j]!)⟩

/-- Project the checked procedures into the scheduler's formal machine. -/
def assess (graph : Core.Checked) : Except Frame.WordGraph.Failure Model.Scheduler.Checked := do
  let views ← Frame.WordGraph.ofChecked graph
  let symbols := graph.procs.toArray.map fun q =>
    {name := q.decl.name, origin := q.decl.origin, isPrivate := q.decl.isPrivate,
     slots := q.decl.args.map (fun s => ⟨s.name,s.brand.map fun b => (b.frame,b.index)⟩) : FrameCalls.Proc}
  (Model.Scheduler.infer symbols (graph.procs.toArray.map (·.decl.cold)) (views.map model)).mapError fun e =>
    let v := views[e.proc]?
    let pc := e.block.bind fun i => v.bind fun view => ((sourceBlocks view)[i]?).map Prod.fst
    ⟨(v.map (·.proc.decl.name)).getD "",pc,e.reason⟩

def certify (graph : Core.Checked) : Option Model.Scheduler.Checked := (assess graph).toOption

/-- Obtain the independent machine certificate used by model clients. -/
def project (program : Vive.Core.Checked) : Frontend.Result Model.Scheduler.Checked :=
  (certify program).elim (.error "procedure graph is outside the scheduler model") pure

end Vive.Compiler.Scheduler
