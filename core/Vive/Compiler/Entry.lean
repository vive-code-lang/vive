-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.HostEntry
import Vive.Model.Encoding
import Vive.Runtime.Grants

/-! Select and validate the entry for an executable before interpreting
its graph or rendering its native wrapper. -/

namespace Vive.Compiler

namespace Service

def entry (graph : Core.Checked) (name := "main") : Frontend.Result (Core.CheckedProc × Vive.Runtime.Service.Grants) := do
  let p ← graph.procedure name
  if p.decl.isPrivate then throw "private procedure 'main' is not a host entry"
  if p.decl.args.any (·.live) then throw "main must start with vacant slots"
  let c := p.decl.capabilities
  let grants := Vive.Runtime.Service.Grants.ofEntry c.entry.model
  unless c.entry.model == grants.entry do throw "main needs fresh protocol grants"
  for (ok, exit) in [(true,c.yes),(false,c.no)] do
    unless grants.terminal exit.model do throw "both main exits must close the granted capabilities"
    let nonWord := p.decl.withHostExit ok p.decl.args.length fun live =>
      p.decl.args.any (fun s => live s && s.ty != .word)
    if nonWord then
      throw "executable main must release its owners and return only words"
  return (p,grants)

/-- Protocol grants require the service ABI. Without grants a main
    outside the word ABI selects it only if it is a closed service. -/
def selected (graph : Core.Checked) (name := "main") : Bool :=
  (graph.findProc? name).any fun proc =>
    proc.decl.capabilities.used || (!proc.decl.wordEntryResult.isOk && (entry graph name).isOk)

end Service

def checkWordMain (p : Core.Checked) (name := "main") : Frontend.Result Unit := do
  let entry ← p.entry name
  if entry.decl.args.any (·.live) then throw "executable main must take no input"
  discard <| entry.decl.wordEntryResult

def checkExecutable (p : Core.Checked) (name := "main") : Frontend.Result Unit := do
  if Service.selected p name then
    discard <| Service.entry p name
  else checkWordMain p name

end Vive.Compiler
