-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Model.Encoding
import Vive.Runtime.Observation
import Vive.Core.Reference.Callable
import Vive.Core.Reference.Machine
import Vive.Core.ValueInputs

namespace Vive.Core.Reference.Scheduler

open Machine (Frame Continuation)

private instance : Inhabited System.Row := ⟨System.Row.empty 0⟩

structure Saved where
  cut : Standard.Cut
  held : Standard.Local
  banks : Array System.Row
  actuals : List Nat
  tail : Bool

structure Activation where
  frame : Frame
  stack : List Continuation := []
  held : Standard.Local
  banks : Array System.Row
  saved : List Saved := []

inductive Task where
  | active (a : Activation)
  | returned (stop : Machine.Stop) (held : Standard.Local) (banks : Array System.Row)
  | joining (caller : Activation) (site : Core.Parallel.Site) (cut : Standard.Cut) (left right : Task)

structure World where
  memory : Memory := {}
  protocols : Standard.Shared 3
  nextBank : Nat := 2^63
  allocations : Std.HashMap Nat (Nat × Nat) := {}

def privateBanks (world : World) (args : Array System.Row) (n : Nat) :=
  (args ++ ((List.range n).map (fun i => System.Row.empty (world.nextBank+i))).toArray,
   {world with nextBank := world.nextBank+n})

private def gather (banks : Array System.Row) (actuals : List Nat) :=
  (actuals.map fun i => banks[i]!).toArray

private def restore (banks : Array System.Row) (actuals : List Nat) (returned : Array System.Row) :=
  actuals.zipIdx.foldl (fun (bs : Array System.Row) (i,j) => bs.set! i returned[j]!) banks

theorem gather_size (banks : Array System.Row) (xs : List Nat) : (gather banks xs).size = xs.length := by
  simp [gather]

theorem restore_size (banks returned : Array System.Row) (xs : List Nat) :
    (restore banks xs returned).size = banks.size :=
  xs.zipIdx.foldlRecOn (motive := fun bs : Array System.Row => bs.size = banks.size) _ rfl fun _ h pair _ => by
    cases pair
    simpa [Array.set!_eq_setIfInBounds] using h

def physical (slots : Slots) (banks : Array System.Row) : System.State :=
  banks.toList.zipIdx.map fun (bank,i) =>
    match slots[i]! with
    | some (.word w) => {bank with val := .word w}
    | some (.owner _ cells) =>
      let epoch := match bank.val with | .owner epoch _ => epoch | _ => 0
      {bank with val := .owner epoch cells}
    | _ => {bank with val := .vacant}

def runBank (cfg : Vive.Runtime.Service.RunOptions) (a : Activation) (world : World)
    (op : IR.Bank) (yes no : Nat) : Frontend.Result (Task × World) := do
  let some (ok,rows) := System.exec op.model (physical a.frame.slots a.banks) cfg.branch
    | throw "reference: bank operation faulted"
  let mut banks := rows.toArray
  let mut slots := a.frame.slots
  let mut mem := world.memory
  if ok then
    match op with
    | .restore i _ =>
      let .word w := banks[i]!.val | throw "reference: restore did not produce a word"
      slots := slots.set! i (some (.word w))
    | .views i _ | .copy i .. =>
      let some (.owner id _) := slots[i]! | throw "reference: expected an owner"
      let .owner _ cells := banks[i]!.val | throw "reference: bank lost its owner"
      slots := slots.set! i (some (.owner id cells))
    | .cleanup =>
      for (slot,i) in a.frame.proc.decl.slots.zipIdx do
        if ValueInputs.retained a.frame.proc.decl i then
          banks := banks.set! i a.banks[i]!
        else if slot.ty == .word || slot.ty == .owner then
          if let some value := slots[i]! then mem := Core.Reference.release value mem
          slots := slots.set! i none
    | _ => pure ()
  return (.active {a with banks, frame := {a.frame with slots, pc := if ok then yes else no}}, {world with memory := mem})

private abbrev runtime := Standard.runtime 1 Standard.ticket

def partition (cut : Standard.Cut) (held : Standard.Local) : Frontend.Result (Standard.Local × Standard.Local) :=
  (runtime.split cut held).elim (.error "reference: invalid capability partition") pure

def rejoin (cut : Standard.Cut) (left right : Standard.Local) : Frontend.Result Standard.Local :=
  (runtime.join cut left right).elim (.error "reference: invalid capability join") pure

def runProtocol (cfg : Vive.Runtime.Service.RunOptions) (a : Activation) (world : World)
    (op : Standard.Op) (yes no : Nat) : Frontend.Result (Task × World) := do
  let row := System.Row.empty 0
  let (operand, rows) ← match op with
    | .inl (.sendWord block i) => do
      let v ← Core.Reference.readArg a.frame.slots (.reg i)
      pure (Sum.inl (.sendWord block 0), [{row with val := .word v}])
    | .inl (.recvWord block _) => pure (Sum.inl (.recvWord block 0), [row])
    | _ => pure (op, [])
  let held := ((rows,a.held.1.2),a.held.2)
  let event : Standard.Event := ((cfg.allocation,cfg.channelIO),1,⟨some ⟨cfg.deliver,cfg.ack⟩,cfg.cancel⟩)
  match runtime.prim operand held world.protocols event with
  | none => throw "reference: protocol operation faulted"
  | some .wait => return (.active a,world)
  | some (.next ok next shared) =>
    let mut slots := a.frame.slots
    if let .inl (.recvWord _ i) := op then
      if ok then
        let [.mk _ _ (.word v) _ _] := next.1.1 | throw "reference: receive returned no word"
        slots := slots.set! i (some (.word v))
    let frame := {a.frame with slots, pc := if ok then yes else no}
    return (.active {a with frame, held := (([],next.1.2),next.2)}, {world with protocols := shared})

@[simp] def allocation? (d : Proc) : Instr → Option (Nat × Nat × Bool)
  | .step (.alloc i _) _ no | .step (.fromWords i _) _ no => some (i,no,true)
  | .step (.reserve i _) _ no => if d.slots[i]!.ty == Core.Ty.owner then some (i,no,false) else none
  | _ => none

@[noinline] def advanceFrame (graph : Core.Checked) (cfg : Vive.Runtime.Service.RunOptions) (policy : Core.RunPolicy) (a : Activation) (world : World) :
    Frontend.Result (Task × World) := do
  let f := a.frame
  let ins := f.proc.code[f.pc]!
  let allocation := allocation? f.proc.decl ins
  if let some (i,no,issue) := allocation then
    let b := a.banks[i]!
    if !cfg.allocation || cfg.deny == some (b.bank,b.next) || (issue && b.next ≥ 2^64-1) then
      return (.active {a with frame := {f with pc := no}},world)
  match ← Core.Reference.Machine.advance graph policy f a.stack world.memory with
  | .stop stop mem => return (.returned stop a.held a.banks, {world with memory := mem})
  | .next frame stack mem =>
    let mut world := {world with memory := mem}
    let mut banks := a.banks
    if let some (i,_,true) := allocation then
      if let some (.owner id _) := frame.slots[i]! then
        let b := banks[i]!
        world := {world with allocations := world.allocations.insert id (b.bank,b.next)}
        banks := banks.set! i {b with next := b.next+1, val := .owner b.next #[]}
    match ins with
    | .step (.move src dst) .. => banks := (banks.set! src a.banks[dst]!).set! dst a.banks[src]!
    | .step (.drop i) .. =>
      if f.proc.decl.slots[i]!.ty == Core.Ty.owner then
        let b := banks[i]!
        banks := banks.set! i (b.close?.getD b)
    | _ => pure ()
    let next := {a with frame, stack, banks}
    match ins with
    | .step (.call _ _ actuals windows) _ _ =>
      if !windows.isEmpty && stack.length == a.stack.length then return (.active next,world)
      let cut := Core.Capabilities.callCut f.proc f.pc frame.proc.decl
      let (passed,kept) ← partition cut a.held
      let (childBanks,nextWorld) := privateBanks world (gather banks actuals) frame.proc.decl.locals.length
      let saved := {cut, held := kept, banks, actuals, tail := f.proc.decl.body[f.pc]!.tailCall : Saved}
      return (.active {next with held := passed, banks := childBanks, saved := saved :: a.saved},nextWorld)
    | .ret _ =>
      let caller :: saved := a.saved | throw "reference: missing call continuation"
      let held ← rejoin caller.cut a.held caller.held
      let held := if caller.tail then ((held.1.1,{a.held.1.2 with owned := held.1.2.owned}),held.2) else held
      return (.active {next with held, saved
                                 banks := restore caller.banks caller.actuals banks},world)
    | _ => return (.active next,world)

def active (graph : Core.Checked) (cfg : Vive.Runtime.Service.RunOptions) (policy : Core.RunPolicy) (a : Activation) (world : World) :
    Frontend.Result (Task × World) := do
  let f := a.frame
  let ins := f.proc.code[f.pc]!
  match ins with
  | .step (.bank op) yes no => runBank cfg a world op yes no
  | .step (.protocol op) yes no => runProtocol cfg a world op.model yes no
  | .step .choice yes no =>
    return (.active {a with frame := {f with pc := if cfg.branch then yes else no}}, world)
  | .step .joinStart _ no =>
    if !policy.admitParallel && !f.proc.decl.body[f.pc]!.totalFork then
      return (.active {a with frame := {f with pc := no}}, world)
    let site ← Core.Parallel.site f.proc f.pc
    let child := fun (arm : Core.Parallel.Arm) => do
      let q ← Core.Reference.Machine.findProc graph arm.name
      let args := (arm.slots.map fun i => f.slots[i]!).toArray
      pure (Core.Reference.Machine.frame q args)
    let left ← child site.left
    let right ← child site.right
    let cut := Core.Capabilities.forkCut f.proc site left.proc.decl right.proc.decl
    let (l,r) ← partition cut a.held
    let slots := Core.Reference.moveArgs f.slots (site.left.slots ++ site.right.slots)
    let (lb,world) := privateBanks world (gather a.banks site.left.slots) left.proc.decl.locals.length
    let (rb,world) := privateBanks world (gather a.banks site.right.slots) right.proc.decl.locals.length
    return (.joining {a with frame := {f with slots}} site cut
      (.active {frame := left, held := l, banks := lb}) (.active {frame := right, held := r, banks := rb}),world)
  | _ => advanceFrame graph cfg policy a world

/-- Select one active frame or finish the nearest ready join. The same
    traversal serves the closed interpreter and explicit provider replies. -/
def visit {σ : Type} (advance : Activation → σ → Frontend.Result (Task × σ)) (tick : Nat) (world : σ) :
    Task → Frontend.Result (Task × σ)
  | .active a => advance a world
  | .returned stop held banks => pure (.returned stop held banks,world)
  | .joining a site cut left right => do
    match left,right with
    | .returned (.fault msg) held banks, _ | _, .returned (.fault msg) held banks =>
      return (.returned (.fault msg) held banks,world)
    | .returned (.returned l xs) lc lb, .returned (.returned r ys) rc rb =>
      let slots := Core.Reference.restoreArgs (Core.Reference.restoreArgs a.frame.slots site.left.slots xs) site.right.slots ys
      let banks := restore (restore a.banks site.left.slots lb) site.right.slots rb
      return (.active {a with frame := {a.frame with pc := site.continuation l r, slots}, held := ← rejoin cut lc rc, banks},world)
    | _, _ =>
      let takeLeft := match left,right with
        | .returned .., _ => false
        | _, .returned .. => true
        | _, _ => tick % 2 == 0
      if takeLeft then
        let (child,world) ← visit advance (tick/2) world left
        return (.joining a site cut child right,world)
      else
        let (child,world) ← visit advance (tick/2) world right
        return (.joining a site cut left child,world)

abbrev step (graph : Core.Checked) (cfg : Vive.Runtime.Service.RunOptions) (policy : Core.RunPolicy) :=
  visit (active graph cfg policy)

structure Outcome where
  stop : Machine.Stop
  memory : Memory
  held : Standard.Local
  banks : Array System.Row
  protocols : Standard.Shared 3

/-- Initialize the root and its private banks in the caller's store. -/
@[inline] def boot (root : CheckedProc) (args : Slots) (grants : Vive.Runtime.Service.Grants)
    (memory : Memory) (id : Nat) : Task × World :=
  let (banks,start) := privateBanks {protocols := grants.shared, memory} (System.initial args.size).toArray root.decl.locals.length
  (.active {frame := Machine.frame root args, held := grants.initial id, banks},start)

/-- Assemble the root's receipt using the release history of the final store. -/
@[inline] def report (stop : Machine.Stop) (held : Standard.Local) (returned : Array System.Row)
    (world : World) : Outcome :=
  let receipts := world.memory.released.foldl (fun (byBank : Std.HashMap Nat (List Nat)) id =>
    match world.allocations[id]? with
    | some (bank,epoch) => byBank.alter bank (fun epochs => some (epoch :: epochs.getD []))
    | none => byBank) {}
  let rows := returned.map fun row => {row with receipts := receipts[row.bank]?.getD []}
  ⟨stop,world.memory,held,rows,world.protocols⟩

def execute (graph : Core.Checked) (root : CheckedProc) (args : Slots) (grants : Vive.Runtime.Service.Grants)
    (cfg : Vive.Runtime.Service.RunOptions) (policy : Core.RunPolicy) (fuel : Nat) (memory : Memory) : Frontend.Result Outcome := do
  let (initial,start) := boot root args grants memory 17
  let mut task := initial
  let mut world := start
  for tick in [:fuel+1] do
    if let .returned stop held returned := task then
      return report stop held returned world
    if tick == fuel then break
    let (next,updated) ← step graph cfg policy tick world task
    task := next
    world := updated
  throw s!"execution has not returned after {fuel} steps"

/-- Engine selected once when preparing a reusable host entry. -/
inductive Engine where
  | serial | scheduled

def Engine.select (graph : Checked) : Engine :=
  if graph.procs.any Capabilities.usesSchedule then .scheduled else .serial

@[simp] def Engine.run (engine : Engine) (graph : Checked) (root : CheckedProc) (args : Slots)
    (policy : RunPolicy) (fuel : Nat) (memory : Memory) : Result (Machine.Stop × Memory) :=
  match engine with
  | .serial => Machine.exec graph policy fuel (Machine.frame root args) [] memory
  | .scheduled => do
    let grants := Vive.Runtime.Service.Grants.ofEntry root.decl.capabilities.entry.model
    let out ← execute graph root args grants {} policy fuel memory
    return (out.stop,out.memory)

/-- Execute a callable entry with its actual host memory. Services and bank
    operations share the data machine's calls, byte regions and fault unwind. -/
def callable (graph : Checked) (root : CheckedProc) (args : Slots) (policy : RunPolicy)
    (fuel : Nat) (memory : Memory) : Result (Machine.Stop × Memory) := do
  unless graph.procs.any Capabilities.usesSchedule do
    return ← Engine.serial.run graph root args policy fuel memory
  Capabilities.checkCallableRoot graph root.decl.name
  Engine.scheduled.run graph root args policy fuel memory

theorem Engine.admitted (ok : Capabilities.checkCallableRoot graph root.decl.name = .ok ()) :
    (Engine.select graph).run graph root args policy fuel memory = callable graph root args policy fuel memory := by
  cases scheduled : graph.procs.any Capabilities.usesSchedule <;> simp [select,callable,scheduled,ok]
  rfl

end Vive.Core.Reference.Scheduler
