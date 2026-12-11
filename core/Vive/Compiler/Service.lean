-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.HostEntry
import Vive.Core.SSA.Build
import Vive.Runtime.Observation
import Vive.Core.Check.Capabilities
import Vive.Core.KeyLower
import Vive.Core.Reference.Scheduler.Execution

namespace Vive.Compiler.Service

open Core

/-- Select the observable ABI for a capability-bearing or non-word main procedure. -/
def selected (graph : Core.Checked) : Bool :=
  (graph.findProc? "main").any fun proc => proc.decl.capabilities.used || !proc.decl.wordEntryResult.isOk

def entry (graph : Core.Checked) : Frontend.Result (Core.CheckedProc × Vive.Runtime.Service.Grants) := do
  let p ← Core.Reference.Machine.findProc graph "main"
  if p.decl.isPrivate then throw "private procedure 'main' is not a host entry"
  if p.decl.args.any (·.live) then throw "main must start with vacant slots"
  let c := p.decl.capabilities
  let grants := Vive.Runtime.Service.Grants.ofEntry c.entry.model
  unless c.entry.model == grants.entry do throw "main needs fresh protocol grants"
  for (ok, exit) in [(true,c.yes),(false,c.no)] do
    unless grants.terminal exit.model do throw "both main exits must close the granted capabilities"
    if p.decl.args.any (fun s => p.decl.liveOnExit ok s && s.ty != .word) then
      throw "executable main must release its owners and return only words"
  return (p,grants)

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
