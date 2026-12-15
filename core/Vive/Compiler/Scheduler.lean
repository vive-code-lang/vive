-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Model.Scheduler.Check
import Vive.Frame.WordGraph

namespace Vive.Compiler.Scheduler

def assessFrame (graph : Core.Checked) (localDecisions : Bool) : Certification.Result Model.Scheduler.Checked := do
  let views ← Frame.WordGraph.ofChecked graph localDecisions
  let symbols := graph.procs.toArray.map (·.decl)
  (Model.Scheduler.infer symbols (views.map (·.source))).mapError fun e =>
    let pc := e.block.bind fun i => views[e.proc]?.bind fun v => v.origins[i]?
    ⟨(symbols[e.proc]?.map (·.name)).getD "",pc,e.reason⟩

/-- Keep every successful nominal projection. Otherwise check
    local word decisions while retaining slots with other uses. -/
def assess (graph : Core.Checked) : Certification.Result Model.Scheduler.Checked :=
  match assessFrame graph false with
  | .ok p => .ok p
  | .error e =>
    if Frame.WordGraph.scratchSize graph = 0 then .error e
    else (assessFrame graph true).mapError fun _ => e

def certify (graph : Core.Checked) : Option Model.Scheduler.Checked := (assess graph).toOption

/-- Obtain the independent machine certificate used by model clients. -/
def project (program : Vive.Core.Checked) : Frontend.Result Model.Scheduler.Checked :=
  (certify program).elim (.error "procedure graph is outside the scheduler model") pure

end Vive.Compiler.Scheduler
