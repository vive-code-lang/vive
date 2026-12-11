-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.RuntimeHeader
import Vive.Compiler.Load
import Vive.Core.Destination.Steps
import Vive.Core.KeyLower
import Vive.Compiler.Coverage.Products
import Vive.C.Sync.Workers.Link
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Sync.Source.Comparison
import Vive.C.Sync.Lock.Typed.Comparison
import Vive.C.Sync.TaskPair.Comparison
import Vive.C.Sync.Carried.Response

open Vive.Core Destination.Worker

open Vive.C.Sync.Workers Vive.Compiler.Coverage in
private def selected (program : Checked) (name : String) : IO Unit := do
  let p := (← IO.ofExcept (program.reachable name)).declineAssembly
  let some q := p.findProc? name | throw (IO.userError s!"missing {name}")
  let some role := Role.named name | throw (IO.userError name)
  let (m,u,_) ← IO.ofExcept (products program p name).providerUnit
  unless (connect p q u (m.symbol name) role).isSome do throw (IO.userError s!"invalid source or C worker at {name}")

open Vive.C.Sync in
private def sharedMethods (req : Vive.Compiler.Rendered.Request) (input : Checked) (root : String) : IO Unit := do
  let g ← IO.ofExcept (Vive.Compiler.Rendered.Callbacks.produce req input root)
  for q in g.program.procs do
    if let some role := Carried.role q.decl.sourceName then
      let sym := g.module_.symbol q.decl.name
      let some r := Source.reference g.program q.decl.name | throw (IO.userError ("missing method " ++ q.decl.name))
      unless (Carried.link? r.found g.output.unit sym role).isSome do
        throw (IO.userError s!"invalid shared transfer at {root}/{q.decl.name}")

open Vive.C.Sync in
private def synchronization : IO Unit := do
  let text ← IO.FS.readFile "runtime/sync.c"
  unless Runtime.Installed text do throw (IO.userError "sync.c is outside the atomic and shared-cell provider contract")
  let program ← Vive.Compiler.load "std/sync.vive"
  for op in Atomic.all do
    selected program (Atomic.Public.name op)
  for name in ["cancel_new","cancel_clone","cancel_request","cancel_requested","cancel_check","cancel_release"] do
    selected program name
  let trusted := (← IO.FS.realPath "std/sync.vive").toString
  let req : Vive.Compiler.Rendered.Request := {symbol := "vive_joined",options := {trusted := [trusted]}}
  let input ← Vive.Compiler.load (← IO.FS.realPath "std/tests/sync/stop.vive").toString
  let g ← IO.ofExcept (Vive.Compiler.Rendered.Callbacks.produce req input "cancel_join")
  let some r := Source.reference g.program "cancel_join" | throw (IO.userError "missing joined client")
  let q := r.body
  let b ← IO.ofExcept (Vive.C.Sync.Native.connect g.program q g.output.unit req.symbol (g.module_.symbol "cancel_join"))
  let s ← IO.ofExcept (Source.select r.found b.source.config b.source.seed)
  IO.println s!"The source handshake covers {s.plan.closure.nodes.length} paired states and finishes under fair instruction priorities."
  IO.println s!"The emitted pthread handshake covers {b.worker.closure.nodes.length} paired states, returning {b.source.config.final_} after cleanup."
  let tasks ← Vive.Compiler.load (← IO.FS.realPath "std/tests/sync/tasks.vive").toString
  sharedMethods req tasks "grouped"
  let store ← Vive.Compiler.load (← IO.FS.realPath "std/tests/sync/store.vive").toString
  sharedMethods req store "run"
  let worker ← IO.ofExcept (Vive.Compiler.Rendered.Callbacks.produce req tasks "pair")
  let some r := Source.reference worker.program "pair" | throw (IO.userError "missing task caller")
  let t ← IO.ofExcept (TaskPair.select r.found TaskPair.request)
  let c ← IO.ofExcept (TaskPair.Generated.checkImage worker.output.unit req.symbol (worker.module_.symbol "pair") TaskPair.request)
  IO.println s!"The paired tasks require {t.needed} primary turns on input zero and cover {(c.plan true).closure.nodes.length} paired C states."
  let lock ← Vive.Compiler.load (← IO.FS.realPath "std/tests/sync/lock.vive").toString
  let worker ← IO.ofExcept (Vive.Compiler.Rendered.Callbacks.produce req lock "after_error")
  let some r := Lock.Typed.reference worker.program "after_error" | throw (IO.userError "missing shared edit caller")
  unless (Lock.Typed.select r.found Lock.delta).isSome do throw (IO.userError "expected the shared edit and recovery in the selected source graph")
  let header ← Vive.C.RuntimeHeader.read "runtime"
  unless (Lock.install header text).isSome && decide (Lock.Image worker.output.unit req.symbol (worker.module_.symbol "after_error") Lock.delta) do
    throw (IO.userError "the shared lock caller or its carrier is outside the proved edit and recovery path")
  IO.println "The atomic word and cancellation wrappers agree with their emitted C workers and parsed provider effects."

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
