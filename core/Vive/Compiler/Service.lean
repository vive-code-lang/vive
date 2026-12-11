-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Entry
import Vive.Core.SSA.Build
import Vive.Runtime.Observation
import Vive.Core.Reference.Scheduler.Execution

namespace Vive.Compiler.Service

open Core

def run (graph : Core.Checked) (cfg : Vive.Runtime.Service.RunOptions) : Frontend.Result String := do
  let graph := graph.declineAssembly
  let (root,grants) ← entry graph
  let count := root.decl.args.length
  let policy : Core.RunPolicy := {maxElements := if cfg.allocation then ({} : Core.RunPolicy).maxElements else 0}
  let out ← Core.Reference.Scheduler.execute graph root (Array.replicate count none) grants cfg policy 100000
    {regions := graph.byteData.map ByteArray.mk}
  match out.stop with
  | .fault message => throw message
  | .returned ok slots =>
    let rows := (Core.Reference.Scheduler.physical slots out.banks).take count
    return Vive.Runtime.Service.observe grants ok ((rows,out.held.1.2),out.held.2) out.protocols

end Vive.Compiler.Service
