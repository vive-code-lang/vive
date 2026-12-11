-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Model.Scheduler.Check
import Vive.Frame.WordGraph

namespace Vive.Compiler.Scheduler

/-- Project the checked procedures into the scheduler's formal machine. -/
def assess (graph : Core.Checked) : Certification.Result Model.Scheduler.Checked := do
  let views ← Frame.WordGraph.ofChecked graph
  let procs := graph.procs.toArray
  let symbols := procs.map fun q =>
    {name := q.decl.name, origin := q.decl.origin, isPrivate := q.decl.isPrivate,
     slots := q.decl.args.map (fun s => ⟨s.name,s.brand.map fun b => (b.frame,b.index)⟩) : FrameCalls.Proc}
  (Model.Scheduler.infer symbols (procs.map (·.decl.cold)) (views.map (·.source))).mapError fun e =>
    let pc := e.block.bind fun i => views[e.proc]?.bind fun v => v.origins[i]?
    ⟨(symbols[e.proc]?.map (·.name)).getD "",pc,e.reason⟩

def certify (graph : Core.Checked) : Option Model.Scheduler.Checked := (assess graph).toOption

/-- Obtain the independent machine certificate used by model clients. -/
def project (program : Vive.Core.Checked) : Frontend.Result Model.Scheduler.Checked :=
  (certify program).elim (.error "procedure graph is outside the scheduler model") pure

end Vive.Compiler.Scheduler
