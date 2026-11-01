-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.LowLevelRun
import Vive.Values.Check.Capabilities
import Vive.Values.KeyLower
import Vive.Values.Reference.Scheduler

namespace Vive.Compiler.Service

open Values

def entry (graph : Values.Checked) : Frontend.Result (Values.CheckedProc × LowLevel.Grants) := do
  let p ← Values.Reference.Machine.findProc graph "main"
  if p.decl.isPrivate then throw "private procedure 'main' is not a host entry"
  if p.decl.args.any (·.live) then throw "main must start with vacant slots"
  let c := p.decl.capabilities
  let grants := LowLevel.Grants.ofEntry c.entry
  unless c.entry == grants.entry do throw "main needs fresh protocol grants"
  for (ok, exit) in [(true,c.yes),(false,c.no)] do
    unless grants.terminal exit do throw "both main exits must close the granted capabilities"
    if p.decl.args.any (fun s => p.decl.liveOnExit ok s && s.ty != .word) then
      throw "executable main must release its owners and return only words"
  return (p,grants)

def run (graph : Values.Checked) (cfg : LowLevel.RunOptions) : Frontend.Result String := do
  let (root,grants) ← entry graph
  let count := root.decl.args.length
  let policy : Values.RunPolicy := {maxElements := if cfg.allocation then ({} : Values.RunPolicy).maxElements else 0}
  let out ← Values.Reference.Scheduler.execute graph root (Array.replicate count none) grants cfg policy 100000
    {regions := graph.byteData.map ByteArray.mk}
  match out.stop with
  | .fault message => throw message
  | .returned ok slots =>
    let rows := (Values.Reference.Scheduler.physical slots out.banks).take count
    return LowLevel.observe grants ok ((rows,out.held.1.2),out.held.2) out.protocols

end Vive.Compiler.Service
