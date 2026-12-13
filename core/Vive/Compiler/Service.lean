-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Entry
import Vive.Compiler.Service.Launch
import Vive.Core.SSA.Build
import Vive.Runtime.Observation
import Vive.Core.Reference.Scheduler.Execution

namespace Vive.Compiler.Service

open Core

/-- Project the final state of the stock scheduler without changing its launch or fuel. -/
@[inline] def runWith (graph : Core.Checked) (cfg : Runtime.Service.RunOptions)
    (read : Runtime.Service.Grants → Bool → Standard.Local → Standard.Shared 3 → Frontend.Result α) (name := "main") :
    Frontend.Result α := do
  let graph := graph.declineAssembly
  let (root,grants) ← entry graph name
  let count := root.decl.args.length
  let out ← Core.Reference.Scheduler.execute graph root (Launch.args root) grants cfg
    (Launch.policy cfg) Worker.fuel (Launch.memory graph)
  match out.stop with
  | .fault message => throw message
  | .returned ok slots =>
    let rows := (Core.Reference.Scheduler.physical slots out.banks).take count
    read grants ok ((rows,out.held.1.2),out.held.2) out.protocols

def run (graph : Core.Checked) (cfg : Runtime.Service.RunOptions) (name := "main") : Frontend.Result String :=
  runWith graph cfg (name := name) fun grants ok x g => .ok (Runtime.Service.observe grants ok x g)

end Vive.Compiler.Service
