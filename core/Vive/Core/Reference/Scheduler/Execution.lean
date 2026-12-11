-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Model.Encoding
import Vive.Runtime.Observation
import Vive.Core.Check.Capabilities
import Vive.Core.Reference.Machine.Execution
import Vive.Core.Reference.Scheduler.Sweep

namespace Vive.Core.Reference

/-- The scheduler and its transfer proofs use the same vacant row for a missing bank. -/
scoped instance rowDefault : Inhabited System.Row := ⟨System.Row.empty 0⟩

namespace Scheduler

open Machine (Frame Continuation)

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

abbrev AllocationLog := Std.HashMap Nat (Nat × Nat)

structure World where
  memory : Memory := {}
  protocols : Standard.Shared 3
  nextBank : Nat := 2^63
  allocations : AllocationLog := {}

/-- Argument banks are numbered by position. Private banks are
    allocated separately from the world counter. -/
def inputBanks (arity : Nat) : Array System.Row :=
  Array.ofFn fun i : Fin arity => System.Row.empty i.val

@[simp] theorem inputBanks_size (arity : Nat) : (inputBanks arity).size = arity := by
  simp [inputBanks]

theorem inputBank (at_ : (inputBanks n)[i]? = some r) : i < n ∧ r = System.Row.empty i := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp at_
  exact ⟨by simpa using bound, by simpa [inputBanks] using eq.symm⟩

theorem inputBanks_eq_initial (n : Nat) : inputBanks n = (System.initial n).toArray := by
  apply Array.ext (by simp [System.initial])
  intro i hi hj
  simp [inputBanks,System.initial]

def privateBanks (world : World) (args : Array System.Row) (n : Nat) :=
  (args ++ ((List.range n).map (fun i => System.Row.empty (world.nextBank+i))).toArray,
   {world with nextBank := world.nextBank+n})

/-- Append banks directly to the argument vector. A procedure without locals
    reuses its argument banks and allocation counter. -/
private def allocatePrivate (w : World) (args : Array System.Row) (n : Nat) :=
  if n = 0 then (args, w)
  else (n.fold (fun i _ banks => banks.push (System.Row.empty (w.nextBank + i))) args,
    { w with nextBank := w.nextBank + n })

@[csimp] private theorem privateBanks_eq_allocate : privateBanks = allocatePrivate := by
  funext w args n
  have extended (k : Nat) :
      k.fold (fun i _ (banks : Array System.Row) => banks.push (System.Row.empty (w.nextBank + i))) args =
        args ++ ((List.range k).map (fun i => System.Row.empty (w.nextBank + i))).toArray := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.fold_succ,ih,List.range_succ]
      apply Array.toList_inj.mp
      simp
  unfold allocatePrivate
  split
  · subst n
    simp [privateBanks]
  · rw [extended,privateBanks]

section
variable {w : World} {args : Array System.Row} {i n : Nat}

@[simp] theorem privateBanks_size : (privateBanks w args n).1.size = args.size+n := by
  simp [privateBanks]

theorem privateBanks_left (inside : i < args.size) : (privateBanks w args n).1[i]? = args[i]? := by
  simp [privateBanks,Array.getElem?_append,inside]

theorem privateBank (outside : args.size ≤ i) (at_ : (privateBanks w args n).1[i]? = some r) :
    i < args.size+n ∧ r = System.Row.empty (w.nextBank + (i-args.size)) := by
  have inside := (Array.getElem?_eq_some_iff.mp at_).1
  rw [privateBanks_size] at inside
  have room : i-args.size < n := by omega
  exact ⟨inside,by simpa [privateBanks,Array.getElem?_append_right outside,room] using at_.symm⟩

end

def epoch (row : System.Row) := match row.val with
  | .owner age _ => age
  | _ => 0

/-- Combine the bank's allocation history with the current physical value. -/
def overlay (r : System.Row) : Option Value → System.Row
  | some (.word x) => {r with val := .word x}
  | some (.owner _ xs) => {r with val := .owner (epoch r) xs}
  | _ => {r with val := .vacant}

def physical (slots : Slots) (banks : Array System.Row) : System.State :=
  List.ofFn fun i : Fin banks.size => overlay banks[i.val] slots[i.val]!

@[simp] theorem physical_length (s : Slots) (banks : Array System.Row) :
    (physical s banks).length = banks.size := by simp [physical]

theorem physical_at (s : Slots) (banks : Array System.Row) (i : Nat) :
    (physical s banks)[i]? = banks[i]?.map (overlay · s[i]!) := by
  by_cases h : i < banks.size
  · simp [physical,List.getElem?_ofFn,h]
  · simp [physical,List.getElem?_ofFn,h,getElem?_neg banks i h]

@[inline] def restoreRow (old rows : Array System.Row) (i : Nat) :=
  rows.set! i old[i]!

def sweep (d : Proc) (old : Array System.Row) (rows : Array System.Row) (memory : Memory) (slots : Slots) :=
  ValueInputs.foldBanks d (Sweep.mk rows memory slots) (Sweep.step (restoreRow old))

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
      let out := sweep a.frame.proc.decl a.banks banks mem slots
      banks := out.rows
      mem := out.memory
      slots := out.slots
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
  match runtime.prim operand held world.protocols cfg.event with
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

/-- The scheduler can disable allocation, deny a specific bank receipt
    or refuse to issue a new receipt from an exhausted bank. -/
abbrev deniesAllocation (cfg : Vive.Runtime.Service.RunOptions) (bank epoch : Nat) (issue : Bool) :=
  !cfg.allocation || cfg.deny == some (bank,epoch) || (issue && epoch ≥ 2^64-1)

abbrev allocationDenied (cfg : Vive.Runtime.Service.RunOptions) (a : Activation) (i : Nat) (issue : Bool) :=
  let b := a.banks[i]!
  deniesAllocation cfg b.bank b.next issue

/-- An installed owner receives the current epoch and advances its bank. -/
@[inline] def issuedRow (row : System.Row) :=
  {row with next := row.next+1, val := .owner row.next #[]}

def issueOwner (banks : Array System.Row) (i : Nat) (log : AllocationLog) :
    Option Value → Array System.Row × AllocationLog
  | some (.owner id _) =>
    let b := banks[i]!
    (banks.set! i (issuedRow b), log.insert id (b.bank,b.next))
  | _ => (banks,log)

@[noinline] def advanceFrame (graph : Core.Checked) (cfg : Vive.Runtime.Service.RunOptions) (policy : Core.RunPolicy) (a : Activation) (world : World) :
    Frontend.Result (Task × World) := do
  let ⟨f,callStack,grants,rows,callers⟩ := a
  let ins := f.proc.code[f.pc]!
  let allocation := allocation? f.proc.decl ins
  if let some (i,no,issue) := allocation then
    if allocationDenied cfg a i issue then
      return (.active {a with frame := {f with pc := no}},world)
  match ← Core.Reference.Machine.advance graph policy f callStack world.memory with
  | .stop stop mem => return (.returned stop grants rows, {world with memory := mem})
  | .next frame stack mem =>
    let (banks,allocations) := match allocation with
      | some (i,_,true) => issueOwner rows i world.allocations frame.slots[i]!
      | _ => (rows,world.allocations)
    let world := {world with memory := mem, allocations}
    let banks := match ins with
      | .step (.move src dst) .. => (banks.set! src rows[dst]!).set! dst rows[src]!
      | .step (.drop i) .. =>
        if f.proc.decl.slots[i]!.ty == Core.Ty.owner then
          let b := banks[i]!
          banks.set! i (b.close?.getD b)
        else banks
      | _ => banks
    let next := {a with frame, stack, banks}
    match ins with
    | .step (.call _ _ actuals windows) _ _ =>
      if !windows.isEmpty && stack.length == callStack.length then return (.active next,world)
      let cut := Core.Capabilities.callCut f.proc f.pc frame.proc.decl
      let (passed,kept) ← partition cut grants
      let (childBanks,nextWorld) := privateBanks world (gatherArgs banks actuals) frame.proc.decl.locals.length
      let saved := {cut, held := kept, banks, actuals, tail := f.proc.decl.body[f.pc]!.tailCall : Saved}
      return (.active {next with held := passed, banks := childBanks, saved := saved :: callers},nextWorld)
    | .ret _ =>
      let caller :: saved := callers | throw "reference: missing call continuation"
      let held ← rejoin caller.cut grants caller.held
      let held := if caller.tail then ((held.1.1,{grants.1.2 with owned := held.1.2.owned}),held.2) else held
      return (.active {next with held, saved
                                 banks := restoreArgs caller.banks caller.actuals banks},world)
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
      let args := gatherArgs f.slots arm.slots
      pure (Core.Reference.Machine.frame q args)
    let left ← child site.left
    let right ← child site.right
    let cut := Core.Capabilities.forkCut f.proc site left.proc.decl right.proc.decl
    let (l,r) ← partition cut a.held
    let slots := Core.Reference.moveArgs f.slots (site.left.slots ++ site.right.slots)
    let (lb,world) := privateBanks world (gatherArgs a.banks site.left.slots) left.proc.decl.locals.length
    let (rb,world) := privateBanks world (gatherArgs a.banks site.right.slots) right.proc.decl.locals.length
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
      let banks := restoreArgs (restoreArgs a.banks site.left.slots lb) site.right.slots rb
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

/-- Construct the bank table shared by the interpreter's root and its proof models. -/
@[inline] def rootBanks (root : CheckedProc) (args : Slots) (grants : Vive.Runtime.Service.Grants) (memory : Memory) :=
  privateBanks {protocols := grants.shared, memory} (inputBanks args.size) root.decl.locals.length

/-- Initialize the root and its private banks in the caller's store. -/
@[inline] def boot (root : CheckedProc) (args : Slots) (grants : Vive.Runtime.Service.Grants)
    (memory : Memory) (id : Nat) : Task × World :=
  let (banks,start) := rootBanks root args grants memory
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

end Scheduler
end Vive.Core.Reference
