-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Reference.FrameOccupancy.Arena.Explore
import Vive.Core.Reference.FrameOccupancy.Arena.Grants
import Vive.Core.Reference.FrameOccupancy.Arena.Execution

open Vive Core Reference Ownership

private def graph (program : Checked) (entry : String) : IO Checked := do
  IO.ofExcept (program.reachable entry)

private def source (p : Checked) : Program :=
  {records := p.records,procs := p.procs.map (·.decl)}

private def certify (p : Checked) (entry : String) : IO (Arena.Certificate (source p) p entry) := do
  let c ← IO.ofExcept (Arena.certify (source p) p entry)
  unless decide (Interleaving.Hosted.Control p c.names) do
    throw (IO.userError s!"{entry} has unsupported workers")
  return c

private def run (p : Checked) (entry : String) (input expected : List Nat) (policy : RunPolicy := {}) : IO Unit := do
  let g ← graph p entry
  let cert ← certify g entry
  let args : Slots := (input.map (fun n => some (.word n.toUInt64))).toArray ++ #[none]
  let grants := Runtime.Service.Grants.ofEntry cert.root.decl.capabilities.entry.model
  let (banks,world) := Scheduler.privateBanks {protocols := grants.shared} (System.initial args.size).toArray cert.root.decl.locals.length
  let post (out : Machine.Stop) (w : Scheduler.World) (_ : Unit) : Bool :=
    w.memory.arenas.isEmpty && w.memory.held == 0 && match out with
      | .returned false _ => expected.isEmpty
      | .returned true values => (Destination.ticketIndex values input.length).any expected.contains
      | .fault _ => false
  let task := Interleaving.Execution.start cert.root args banks
  let _ ← IO.ofExcept (Arena.explore (fun _ => .word) Interleaving.Hosted.closed g {} policy post 128 task (world,()))
  IO.println s!"{entry} {input} reaches {expected} with no pending arena on every schedule"

def main : IO Unit := do
  let p ← Compiler.load "std/tests/sync/destinations.vive"
  run p "reserve" [0] [0]
  run p "reserve" [128] [43]
  run p "scatter" [] [1725,0]
  run p "contest" [] [1,2]
  run p "contest" [] [] {denyAttempt := some 0}
  let tasks ← Compiler.load "std/tests/sync/tasks.vive"
  let grouped ← graph tasks "grouped"
  let c ← certify grouped "grouped"
  let some lane := grouped.procs.find? fun q => q.code.any (· matches .step (.destination (.fill ..)) ..)
    | throw (IO.userError "missing specialized ticket worker")
  let some issuer := grouped.procs.find? fun q => q.code.any (· matches .step (.destination (.claim ..)) ..)
    | throw (IO.userError "missing specialized issuer")
  unless (Destination.Worker.certify? lane issuer).isSome do
    throw (IO.userError "specialized worker cannot project its ticket")
  IO.println s!"grouped ({c.names.length} procedures) and specialized worker/issuer checked"
  let s : Slots := #[some (.reference (.opaque "destinations" 0)),some (.word 0),some (.owner 0 #[])]
  let issued : Memory := { arenas := ({} : Std.HashMap Nat Arena.Cells).insert 0 #[.reserved],nextArena := 1 }
  let fill := DestinationOp.fill 0 1 2
  let _ ← IO.ofExcept (Arena.checkAccess (fun _ => .owner) .owner s issued fill)
  let out ← IO.ofExcept (runOp {} s issued (.destination fill))
  if (Arena.checkAccess (fun _ => .owner) .owner s out.mem fill).isOk then
    throw (IO.userError "reused a ticket after publication")
  IO.println "A duplicate fill of an allocated payload was rejected."
