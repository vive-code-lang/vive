-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Destination.Steps

open Vive.Core Destination.Worker

def main : IO Unit := do
  let program ← Vive.Compiler.load "std/tests/sync/tasks.vive"
  let some worker := program.findProc? "task_lane" | throw <| IO.userError "missing worker"
  let some issuer := program.findProc? "claim" | throw <| IO.userError "missing issuer"
  let some cert := certify? worker issuer | throw <| IO.userError "queue worker outside proved profile"
  -- Branch past the fill while the job owns a result ticket.
  let some pc := worker.code.findIdx? (fun i => i matches .step (.destination (.fill ..)) ..)
    | throw <| IO.userError "missing fill"
  let some (.step _ yes _) := worker.code[pc]? | throw <| IO.userError "missing publication edge"
  if (Profile.mk worker cert.dst).checkAt (some ⟨issuer,cert.src⟩) false pc (.jump yes) then
    throw <| IO.userError "accepted a path bypassing publication"
  IO.println s!"{worker.decl.name} ({worker.code.size} instructions, ticket {cert.dst.ticket}) and {issuer.decl.name} ({issuer.code.size} instructions, ticket {cert.src.ticket}) satisfy the worker projection. Bypassing publication failed as expected."
