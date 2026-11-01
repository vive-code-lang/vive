-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Program
import Vive.Compiler.Service
import Vive.Values.Reference.WordEntry

namespace Vive.Compiler

def Program.checkExecutable (p : Program) : Frontend.Result Unit := do
  discard <| p.entry "main"
  if p.serviceMain then
    discard <| Service.entry p.graph
  else Values.Reference.checkMain p.graph

def Program.reference (p : Program) (args : List String) : Frontend.Result String := do
  let named := (Values.Reference.splitRunArgs args).toOption.bind fun (positions,_) => positions.head?
  if p.serviceMain && (named.isNone || named == some "main") then
    let flags := if args.head? == some "main" then args.drop 1 else args
    let options ← LowLevel.RunOptions.parse {} flags
    return ← Service.run (← p.reachable "main") options
  if p.graph.procs.any Values.Capabilities.usesSchedule then
    let request ← Values.Reference.WordRequest.parse args
    let reachable ← p.reachable request.name
    if reachable.procs.any Values.Capabilities.usesSchedule then return ← Service.words reachable request
  Values.Reference.runEntry p.graph args

end Vive.Compiler
