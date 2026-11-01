-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.LowLevelRun
import Vive.Values.Check.Capabilities
import Vive.Values.KeyLower
import Vive.Values.Reference.WordEntry

namespace Vive.Compiler.Service

open Values
open Values.Reference (Slots Memory)
open Values.Reference.Machine (Frame Continuation)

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

private instance : Inhabited System.Row := ⟨System.Row.empty 0⟩

private structure Saved where
  cut : Standard.Cut
  held : Standard.Local
  banks : Array System.Row
  actuals : List Nat
  tail : Bool

private structure Activation where
  frame : Frame
  stack : List Continuation := []
  held : Standard.Local
  banks : Array System.Row
  saved : List Saved := []

private inductive Task where
  | active (a : Activation)
  | returned (ok : Bool) (slots : Slots) (held : Standard.Local) (banks : Array System.Row)
  | joining (caller : Activation) (site : Values.Parallel.Site) (cut : Standard.Cut) (left right : Task)

private structure World where
  memory : Memory := {}
  protocols : Standard.Shared 3
  nextBank : Nat := 2^63

private def privateBanks (world : World) (args : Array System.Row) (n : Nat) :=
  (args ++ ((List.range n).map (fun i => System.Row.empty (world.nextBank+i))).toArray,
   {world with nextBank := world.nextBank+n})

private def gather (banks : Array System.Row) (actuals : List Nat) :=
  (actuals.map fun i => banks[i]!).toArray

private def restore (banks : Array System.Row) (actuals : List Nat) (returned : Array System.Row) :=
  actuals.zipIdx.foldl (fun (bs : Array System.Row) (i,j) => bs.set! i returned[j]!) banks

private def physical (slots : Slots) (banks : Array System.Row) : System.State :=
  banks.toList.zipIdx.map fun (bank,i) =>
    match slots[i]! with
    | some (.word w) => {bank with val := .word w}
    | some (.owner _ cells) =>
      let epoch := match bank.val with | .owner epoch _ => epoch | _ => 0
      {bank with val := .owner epoch cells}
    | _ => {bank with val := .vacant}

private def runBank (cfg : LowLevel.RunOptions) (a : Activation) (world : World)
    (op : System.Op) (yes no : Nat) : Frontend.Result (Task × World) := do
  let some (ok,rows) := System.exec op (physical a.frame.slots a.banks) cfg.branch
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
    | .clear i => slots := slots.set! i none
    | .cleanup =>
      for (slot,i) in a.frame.proc.decl.slots.zipIdx do
        if ValueInputs.retained a.frame.proc.decl i then
          banks := banks.set! i a.banks[i]!
        else if slot.ty == .word || slot.ty == .owner then
          if let some value := slots[i]! then mem := Values.Reference.release value mem
          slots := slots.set! i none
    | _ => pure ()
  return (.active {a with banks, frame := {a.frame with slots, pc := if ok then yes else no}}, {world with memory := mem})

private abbrev runtime := Standard.runtime 1 Standard.ticket

private def partition (cut : Standard.Cut) (held : Standard.Local) : Frontend.Result (Standard.Local × Standard.Local) :=
  (runtime.split cut held).elim (.error "reference: invalid capability partition") pure

private def rejoin (cut : Standard.Cut) (left right : Standard.Local) : Frontend.Result Standard.Local :=
  (runtime.join cut left right).elim (.error "reference: invalid capability join") pure

private def runProtocol (cfg : LowLevel.RunOptions) (a : Activation) (world : World)
    (op : Standard.Op) (yes no : Nat) : Frontend.Result (Task × World) := do
  let row := System.Row.empty 0
  let (operand, rows) ← match op with
    | .inl (.sendWord block i) => do
      let v ← Values.Reference.readArg a.frame.slots (.reg i)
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

private def active (graph : Values.Checked) (cfg : LowLevel.RunOptions) (policy : Values.RunPolicy) (a : Activation) (world : World) :
    Frontend.Result (Task × World) := do
  let f := a.frame
  let ins := f.proc.code[f.pc]!
  match ins with
  | .step (.bank op) yes no => runBank cfg a world op yes no
  | .step (.protocol op) yes no => runProtocol cfg a world op yes no
  | .step .choice yes no =>
    return (.active {a with frame := {f with pc := if cfg.branch then yes else no}}, world)
  | .step .joinStart _ _ =>
    let site ← Values.Parallel.site f.proc f.pc
    let child := fun (arm : Values.Parallel.Arm) => do
      let q ← Values.Reference.Machine.findProc graph arm.name
      let args := (arm.slots.map fun i => f.slots[i]!).toArray
      pure (Values.Reference.Machine.frame q args)
    let left ← child site.left
    let right ← child site.right
    let cut ← Values.Capabilities.forkCut f.proc site left.proc.decl right.proc.decl
    let (l,r) ← partition cut a.held
    let slots := Values.Reference.moveArgs f.slots (site.left.slots ++ site.right.slots)
    let (lb,world) := privateBanks world (gather a.banks site.left.slots) left.proc.decl.locals.length
    let (rb,world) := privateBanks world (gather a.banks site.right.slots) right.proc.decl.locals.length
    return (.joining {a with frame := {f with slots}} site cut
      (.active {frame := left, held := l, banks := lb}) (.active {frame := right, held := r, banks := rb}),world)
  | _ =>
    let allocation : Option (Nat × Nat × Bool) := match ins with
      | .step (.alloc i _) _ no | .step (.fromWords i _) _ no => some (i,no,true)
      | .step (.reserve i _) _ no => if f.proc.decl.slots[i]!.ty == Values.Ty.owner then some (i,no,false) else none
      | _ => none
    if let some (i,no,issue) := allocation then
      let b := a.banks[i]!
      if !cfg.allocation || cfg.deny == some (b.bank,b.next) || (issue && b.next ≥ 2^64-1) then
        return (.active {a with frame := {f with pc := no}},world)
    match ← Values.Reference.Machine.advance graph policy f a.stack world.memory with
    | .stop (.fault message) _ => throw message
    | .stop (.returned ok slots) mem => return (.returned ok slots a.held a.banks, {world with memory := mem})
    | .next frame stack mem =>
      let world := {world with memory := mem}
      let mut banks := a.banks
      if let some (i,_,true) := allocation then
        if let some (.owner ..) := frame.slots[i]! then
          let b := banks[i]!
          banks := banks.set! i {b with next := b.next+1, val := .owner b.next #[]}
      match ins with
      | .step (.move src dst) .. => banks := (banks.set! src a.banks[dst]!).set! dst a.banks[src]!
      | .step (.drop i) .. =>
        if f.proc.decl.slots[i]!.ty == Values.Ty.owner then
          let b := banks[i]!
          banks := banks.set! i (b.close?.getD b)
      | _ => pure ()
      let next := {a with frame, stack, banks}
      match ins with
      | .step (.call _ _ actuals windows) _ _ =>
        if !windows.isEmpty && stack.length == a.stack.length then return (.active next,world)
        let cut ← Values.Capabilities.callCut f.proc f.pc frame.proc.decl
        let (passed,kept) ← partition cut a.held
        let (childBanks,world) := privateBanks world (gather banks actuals) frame.proc.decl.locals.length
        let saved := {cut, held := kept, banks, actuals, tail := f.proc.decl.body[f.pc]!.tailCall : Saved}
        return (.active {next with held := passed, banks := childBanks, saved := saved :: a.saved},world)
      | .ret _ =>
        let caller :: saved := a.saved | throw "reference: missing call continuation"
        let held ← rejoin caller.cut a.held caller.held
        let held := if caller.tail then ((held.1.1,{a.held.1.2 with owned := held.1.2.owned}),held.2) else held
        return (.active {next with held, saved
                                   banks := restore caller.banks caller.actuals banks},world)
      | _ => return (.active next,world)

/-- The scheduler only selects an active child. Ordinary data operations and
    call custody run on the same checked machine as a standalone worker. -/
private def step (graph : Values.Checked) (cfg : LowLevel.RunOptions) (policy : Values.RunPolicy) (tick : Nat) (world : World) :
    Task → Frontend.Result (Task × World)
  | .active a => active graph cfg policy a world
  | .returned ok slots held banks => pure (.returned ok slots held banks,world)
  | .joining a site cut left right => do
    match left,right with
    | .returned l xs lc lb, .returned r ys rc rb =>
      let slots := Values.Reference.restoreArgs (Values.Reference.restoreArgs a.frame.slots site.left.slots xs) site.right.slots ys
      let banks := restore (restore a.banks site.left.slots lb) site.right.slots rb
      return (.active {a with frame := {a.frame with pc := site.continuation l r, slots}, held := ← rejoin cut lc rc, banks},world)
    | _, _ =>
      let takeLeft := match left,right with
        | .returned .., _ => false
        | _, .returned .. => true
        | _, _ => tick % 2 == 0
      if takeLeft then
        let (child,world) ← step graph cfg policy (tick/2) world left
        return (.joining a site cut child right,world)
      else
        let (child,world) ← step graph cfg policy (tick/2) world right
        return (.joining a site cut left child,world)

private structure Outcome where
  ok : Bool
  slots : Slots
  held : Standard.Local
  banks : Array System.Row
  protocols : Standard.Shared 3

private def execute (graph : Values.Checked) (root : CheckedProc) (args : Slots) (grants : LowLevel.Grants)
    (cfg : LowLevel.RunOptions) (policy : Values.RunPolicy) (fuel : Nat) : Frontend.Result Outcome := do
  let frame := Values.Reference.Machine.frame root args
  let (banks,start) := privateBanks {protocols := grants.shared} (System.initial args.size).toArray root.decl.locals.length
  let mut task := Task.active {frame, held := grants.initial 17, banks}
  let mut world := start
  for tick in [:fuel+1] do
    if let .returned ok slots held returned := task then return ⟨ok,slots,held,returned,world.protocols⟩
    if tick == fuel then break
    let (next,updated) ← step graph cfg policy tick world task
    task := next
    world := updated
  throw s!"execution has not returned after {fuel} steps"

def run (graph : Values.Checked) (cfg : LowLevel.RunOptions) : Frontend.Result String := do
  let (root,grants) ← entry graph
  let count := root.decl.args.length
  let policy : Values.RunPolicy := {maxElements := if cfg.allocation then ({} : Values.RunPolicy).maxElements else 0}
  let out ← execute graph root (Array.replicate count none) grants cfg policy 100000
  let rows := (physical out.slots out.banks).take count
  return LowLevel.observe grants out.ok ((rows,out.held.1.2),out.held.2) out.protocols

def words (graph : Values.Checked) (request : Values.Reference.WordRequest) : Frontend.Result String := do
  let root ← Values.Reference.Machine.findProc graph request.name
  let output ← root.decl.wordEntryResult
  let grants := LowLevel.Grants.ofEntry root.decl.capabilities.entry
  if root.decl.capabilities.used then throw "a callable host entry cannot supply protocol grants"
  let mut inputs := request.inputs
  let mut slots := #[]
  for arg in root.decl.args do
    if arg.live then
      let value :: rest := inputs | throw "missing word input"
      slots := slots.push (some (.word value))
      inputs := rest
    else slots := slots.push none
  unless inputs.isEmpty do throw "too many word inputs"
  let out ← execute graph root slots grants {} request.policy request.fuel
  let word := match out.slots[output]! with | some (.word v) => some v | _ => none
  Values.Reference.wordResult out.ok word

end Vive.Compiler.Service
