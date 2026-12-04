-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Destination.Steps
import Vive.Core.KeyLower
import Vive.C.Sync.Cancel.History

open Vive.Core Destination.Worker

private def selected (program : Checked) (name : String) : IO (Checked × CheckedProc) := do
  let p := (← IO.ofExcept (program.reachable name)).declineAssembly
  let some q := p.findProc? name | throw (IO.userError s!"missing {name}")
  return (p,q)

open Vive.C.Sync in
private def synchronization : IO Unit := do
  let text ← IO.FS.readFile "runtime/sync.c"
  unless Atomic.Checked text do throw (IO.userError "sync.c is outside the atomic provider contract")
  let program ← Vive.Compiler.load "std/sync.vive"
  for op in Atomic.all do
    let name := Atomic.Public.name op
    let (p,q) ← selected program name
    unless (Atomic.Public.select op p q).isSome do throw (IO.userError s!"invalid atomic body {name}")
  for name in ["cancel_new","cancel_clone","cancel_request","cancel_requested","cancel_check","cancel_release"] do
    let (p,q) ← selected program name
    let some op := Reference.Library.Cancellation.Operation.named name | throw (IO.userError name)
    unless op.checked p q do throw (IO.userError s!"invalid cancellation body {name}")
  IO.println "The atomic word and cancellation wrappers have the expected typed calls and parsed C provider effects."

def main : IO Unit := do
  synchronization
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
