-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Reference.FrameOccupancy.Arena.Execution
import Vive.Core.Reference.FrameOccupancy.Arena.Explore
import Vive.Core.Reference.FrameOccupancy.Arena.Grants
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Execution
import Vive.Core.Reference.Interleaving.Partitions
import Vive.Core.Reference.Provider.Shared

open Vive Core Reference Ownership

private def graph (program : Checked) (entry : String) : IO Checked :=
  IO.ofExcept (program.reachable entry)

private def source (p : Checked) : Program :=
  {records := p.records,procs := p.procs.map (·.decl)}

private def certify (p : Checked) (entry : String) : IO ((c : Arena.Certificate (source p) p entry) × Arena.Linear.Certificate c) := do
  let c ← IO.ofExcept (Arena.certify (source p) p entry)
  let linear ← IO.ofExcept (Arena.Linear.certify c)
  let _ ← IO.ofExcept (Arena.Scoped.certify c)
  discard <| IO.ofExcept (Interleaving.Hosted.accessFor p entry c.names |>.mapError reprStr)
  discard <| IO.ofExcept (Interleaving.Hosted.divideFor p entry c.names |>.mapError reprStr)
  return ⟨c,linear⟩

private def run (p : Checked) (entry : String) (input expected : List Nat) (policy : RunPolicy := {}) : IO Unit := do
  let g ← graph p entry
  let ⟨cert,linear⟩ ← certify g entry
  let args : Slots := (input.map (fun n => some (.word n.toUInt64))).toArray ++ #[none]
  let grants := Runtime.Service.Grants.ofEntry cert.root.decl.capabilities.entry.model
  let (banks,world) := Scheduler.privateBanks {protocols := grants.shared} (System.initial args.size).toArray cert.root.decl.locals.length
  let post (out : Machine.Stop) (w : Scheduler.World) (_ : Unit) : Bool :=
    w.memory.arenas.isEmpty && w.memory.held == 0 && w.memory.released.size == w.memory.owners && match out with
      | .returned false _ => expected.isEmpty
      | .returned true values => (Destination.ticketIndex values input.length).any expected.contains
      | .fault _ => false
  let task := Interleaving.Execution.start cert.root args banks
  let _ ← IO.ofExcept (Arena.explore (fun _ => linear.ty) Interleaving.Hosted.closed g {} policy post 128 task (world,()))
  let result := if expected.isEmpty then "refusal" else s!"one of {expected}"
  IO.println s!"{entry} {input} returns {result} with no open arena on every schedule"

/-- The shared bank transports the actual buffer. Siblings wait for
    its holder before they can attempt another claim. -/
private def driver : Interleaving.Hosted.Driver (Bool × Bool) := fun d args m (locked,cancelled) => do
  let mut staged := Array.replicate d.args.length (some (Value.word 5))
  let mut locked := locked
  let mut cancelled := cancelled
  match d.foreignSymbol with
  | some "vv_atomic_load" => staged := staged.set! 1 (some (.word (if cancelled then 1 else 0)))
  | some "vv_atomic_store" => cancelled := true
  | some "vv_shared_lock" =>
    if locked then return (none,locked,cancelled)
    locked := true
  | some "vv_shared_unlock" => locked := false
  | some "vv_shared_new" | some "vv_shared_acquire" | some "vv_shared_release" | some "vv_shared_close"
  | some "vv_atomic_new" | some "vv_atomic_clone" | some "vv_atomic_release" => pure ()
  | _ => throw s!"unexpected task operation {d.sourceName}"
  return (some ⟨true,Provider.commit d args staged true,m⟩,locked,cancelled)

private def taskGroup (g : Checked) (c : Arena.Certificate (source g) g "grouped") (element : Ty) : IO Unit := do
  unless Provider.Shared.covered g do throw (IO.userError "unaccounted provider")
  let grants := Runtime.Service.Grants.ofEntry c.root.decl.capabilities.entry.model
  for (reject,admit,expected) in [(0,true,285),(1,true,304),(0,false,285)] do
    let args : Slots := #[some (.word 4),some (.word reject),none]
    let (banks,world) := Scheduler.privateBanks {protocols := grants.shared} (System.initial args.size).toArray c.root.decl.locals.length
    let task := Interleaving.Execution.start c.root args banks
    let result ← IO.ofExcept (Arena.schedule (fun _ => element) (Provider.Shared.withBank driver) g {} {} task
      (world,(false,false),fun _ => .closed) (List.range 2048) (fun _ _ => admit))
    let (.returned (.returned true out) ..,state,_) := result.val | throw (IO.userError "task group did not complete")
    unless Destination.ticketIndex out 2 == some expected && state.memory.held == 0 && state.memory.arenas.isEmpty do
      throw (IO.userError "task group lost a result or retained storage")
    IO.println s!"grouped(4, {reject}), launch {admit} returned {expected}"

private def allocated := "places: word
fn pending() -> n
  let pool:destinations<owner>, cells:slots<owner>
  let item:owner, view:ref<destinations<owner>>, ticket:destination<owner>@view
  slots.prepare pool 1 ?
  view = &pool
  if try slots.claim(ticket,view,0)
    if try owner.from(item,41)
      slots.fill view ticket item
    else
      slots.cancel view ticket
  slots.finish cells pool
  n = cells.len
  drop(cells)
"

private def mixed := "fn concurrent()
  let a b:destinations<word>, xs ys:slots<word>
  slots.prepare a 1 ?
  if try slots.prepare(b,1)
    slots.finish ys b
    drop(ys)
  slots.finish xs a
  drop(xs)
"

private def certifyScoped (program : Checked) (name : String) : IO (Checked × CheckedProc) := do
  let g ← graph program name
  let c ← IO.ofExcept (Arena.certify (source g) g name)
  let _ ← IO.ofExcept (Arena.Scoped.certify c)
  return (g,c.root)

private def view (id : Nat) := Value.reference (.opaque "destinations" id)

private def cell (m : Memory) (id i : Nat) : Option (Destination.Cell Value) := m.arenas[id]?.bind (·[i]?)

private def filled (m : Memory) (id : Nat) : Option Nat :=
  match cell m id 0 with
  | some .vacant => some 0
  | some (.filled (.word w)) => some w.toNat
  | _ => none

private def borrowed (program : Checked) : IO Unit := do
  let tags : Arena.Tags := fun _ => .word
  let cells : Arena.Cells := #[.vacant,.reserved]
  let mem : Memory := {arenas := (({} : Std.HashMap Nat Arena.Cells).insert 0 cells).insert 1 cells, nextArena := 2, held := 4}
  let (g,write) ← certifyScoped program "write"
  let args : Slots := #[some (view 1),some (.word 1),some (.word 42)]
  let empty := {mem with arenas := mem.arenas.insert 1 #[.vacant,.vacant]}
  unless decide (Arena.Scoped.Available tags write.decl args mem) &&
      !decide (Arena.Scoped.Available tags write.decl args empty) do
    throw (IO.userError "the incoming ticket must belong to the pool named by its view")
  let (.returned true slots,after) ← IO.ofExcept (Scheduler.callable g write args {} 64 mem)
    | throw (IO.userError "failed to publish the incoming ticket")
  unless slots[1]!.isNone && (cell after 1 1 matches some (.filled (.word 42))) &&
      (cell after 0 1 matches some .reserved) do
    throw (IO.userError "publication changed an unrelated ticket")
  let _ ← certifyScoped program "race"
  let (g,launch) ← certifyScoped program "launch"
  for dest in [0,1] do
    let args : Slots := #[some (view 0),some (view dest),none,none]
    unless decide (Arena.Scoped.Available tags launch.decl args mem) do throw (IO.userError "invalid borrowed entry")
    let post (stop : Machine.Stop) (world : Scheduler.World) (_ : Unit) : Bool := Id.run do
      let m := world.memory
      unless m.held == 4 && [0,1].all (fun id => cell m id 1 matches some .reserved) do return false
      let actual := (filled m 0,filled m 1)
      let .returned true slots := stop | return (stop matches .returned false _) && actual == (some 0,some 0)
      let result := (Destination.ticketIndex slots 2,Destination.ticketIndex slots 3)
      if dest == 1 then return actual == (some 1,some 2) && result == actual
      return (result == (some 1,some 0) && actual == (some 1,some 0)) ||
        (result == (some 0,some 2) && actual == (some 2,some 0))
    let grants := Runtime.Service.Grants.ofEntry launch.decl.capabilities.entry.model
    let (banks,world) := Scheduler.privateBanks {protocols := grants.shared,memory := mem}
      (System.initial args.size).toArray launch.decl.locals.length
    let start := Interleaving.Execution.start launch args banks
    let _ ← IO.ofExcept (Arena.explore tags Interleaving.Hosted.closed g {} {} post 128 start (world,()))
  IO.println "Aliased views share one reservation. Independent pools both publish at index zero. Caller tickets survive every schedule."

private def reclaim := "fn reclaim(take pool:destinations<word>) -> cells:slots<word>
  slots.finish cells pool
"

private def owned : IO Unit := do
  let (g,q) ← certifyScoped (← IO.ofExcept (Compiler.fromSource reclaim)) "reclaim"
  let tags : Arena.Tags := fun _ => .word
  let args : Slots := #[some (.opaque "destinations" 0),none]
  let mem : Memory := {arenas := ({} : Std.HashMap Nat Arena.Cells).insert 0 #[.filled (.word 17)], nextArena := 1, held := 1}
  let occupied := {mem with arenas := mem.arenas.insert 0 #[.reserved]}
  unless decide (Arena.Scoped.Available tags q.decl args mem) &&
      !decide (Arena.Scoped.Available tags q.decl args occupied) do
    throw (IO.userError "recovering an input pool requires its outstanding ticket")
  let (.returned true slots,n) ← IO.ofExcept (Scheduler.callable g q args {} 64 mem)
    | throw (IO.userError "failed to recover the input pool")
  let some (.indexed 1 vals) := slots[1]! | throw (IO.userError "missing recovered collection")
  unless n.arenas.isEmpty && n.held == 1 && Destination.ticketIndex vals 0 == some 17 do
    throw (IO.userError "recovery lost the incoming payload")
  IO.println "Taking an open pool transfers its existing payload to the output collection."

def main : IO Unit := do
  let p ← Compiler.load "std/tests/sync/destinations.vive"
  borrowed p
  owned
  run p "reserve" [0] [0]
  run p "reserve" [128] [43]
  run p "scatter" [] [1725,0]
  run p "contest" [] [1,2]
  run p "contest" [] [] {denyAttempt := some 0}
  let allocated ← IO.ofExcept (Compiler.fromSource allocated)
  run allocated "pending" [] [1]
  run allocated "pending" [] [0] {denyAttempt := some 1}
  let both ← graph (← IO.ofExcept (Compiler.fromSource mixed)) "concurrent"
  let concurrent ← IO.ofExcept (Arena.certify (source both) both "concurrent")
  let _ ← IO.ofExcept (Arena.Scoped.certify concurrent)
  if (Arena.Linear.certify concurrent).isOk then
    throw (IO.userError "accepted simultaneous arena owners under the single-arena theorem")
  let run ← IO.ofExcept (Arena.replay (fun _ => .word) both {} 64 (Machine.frame concurrent.root #[]) [] {})
  unless run.val.2.nextArena == 2 && run.val.2.arenas.isEmpty && run.val.2.held == 0 do
    throw (IO.userError "concurrent arenas failed the general replay")
  let tasks ← Compiler.load "std/tests/sync/tasks.vive"
  let grouped ← graph tasks "grouped"
  let ⟨c,law⟩ ← certify grouped "grouped"
  let some lane := grouped.procs.find? fun q => q.code.any (· matches .step (.destination (.fill ..)) ..)
    | throw (IO.userError "missing specialized ticket worker")
  let some issuer := grouped.procs.find? fun q => q.code.any (· matches .step (.destination (.claim ..)) ..)
    | throw (IO.userError "missing specialized issuer")
  unless (Destination.Worker.certify? lane issuer).isSome do
    throw (IO.userError "specialized worker cannot project its ticket")
  IO.println s!"grouped ({c.names.length} procedures) and specialized worker/issuer checked"
  taskGroup grouped c law.ty
  discard <| certify (← graph tasks "pair") "pair"
  let s : Slots := #[some (.reference (.opaque "destinations" 0)),some (.word 0),some (.owner 0 #[])]
  let issued : Memory := { arenas := ({} : Std.HashMap Nat Arena.Cells).insert 0 #[.reserved],nextArena := 1 }
  let fill := DestinationOp.fill 0 1 2
  let _ ← IO.ofExcept (Arena.checkAccess (fun _ => .owner) .owner s issued fill)
  let out ← IO.ofExcept (runOp {} s issued (.destination fill))
  if (Arena.checkAccess (fun _ => .owner) .owner s out.mem fill).isOk then
    throw (IO.userError "reused a ticket after publication")
  IO.println "A duplicate fill of an allocated payload was rejected."
