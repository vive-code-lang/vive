import Vive.Analysis.Worklist
import Vive.Core.Check.Refusals
import Vive.Core.Requirements.Structural
import Vive.Core.Check.Join
import Vive.Core.Check.LoanLiveness
import Vive.Core.IR.Operands
import Vive.Core.SourceScope
import Vive.Core.VacantSuffix

/-! Propagate slot states through the control flow of a checked procedure. -/
namespace Vive.Core

open Check

/-- A standalone final `?` branches to an ordinary refusal. Share one return
    block, including an existing source `return err` when one is present. -/
def Check.expandRefusals (d : Proc) : Proc := Id.run do
  let propagates := fun (line : Line) => line.words.getLast? == some "?"
  let some first := d.body.find? propagates | return d
  let target := d.body.findIdx? (·.words == ["return", "err"])
  let body := d.body.map fun line => if propagates line then
    { line with content := line.words.dropLast ++ ["else", refusalLabel] } else line
  return { d with
    labels := (refusalLabel, target.getD d.body.size) :: d.labels
    body := if target.isSome then body else body.push { location := first.location, content := ["return", "err"] } }

@[inline] def Check.entrySlot (d : Proc) (slot : Slot) : Result SlotState := do
  if !slot.live then return .vacant
  if let some origins := slot.origins then return .loan (← declaredLoan d origins)
  return .live

private def occupancyOf (live : Live) (includePartitions := false) : Occupancy := Id.run do
  let mut state := if live.size ≤ 64 then Occupancy.narrow 0 else Occupancy.wide {}
  for h : i in [:live.size] do
    if live[i].present == some true || (includePartitions && (live[i] matches .partitioned _ true)) then state := state.set i true
  return state

/-- A primitive can change occupancy only at its destination, transferred
    actuals or an explicitly cleared slot. Bulk cleanup visits the frame. -/
private def afterOccupancy (before : Occupancy) (state : Live) (op : Op) (includePartitions := false) : Occupancy :=
  if op matches .bank .cleanup then occupancyOf state includePartitions else
    op.foldOperands before (fun current role i => match role with
      | .read | .address => current
      | _ => current.set i (state[i]!.present == some true || (includePartitions && (state[i]! matches .partitioned _ true)))) (fun current _ => current)

private def remainingParents (live : Live) (ending : List Nat) (parents : List Nat) : List Nat := Id.run do
  let mut pending := parents
  let mut visited : Std.HashSet Nat := {}
  let mut kept := []
  while !pending.isEmpty do
    let parent := pending.head!
    pending := pending.tail!
    if visited.contains parent then continue
    visited := visited.insert parent
    if ending.contains parent then pending := live[parent]!.parents ++ pending
    else kept := parent :: kept
  return kept.reverse

/-- An outgoing window keeps its immediate loans through the body. When
    intermediate local descriptors expire, transfer their outstanding
    result loans to the nearest surviving parents before ending them. -/
private def retireWindows (results : List Nat) (live : Live) (op : Op) :
    Option {out : Live // out.size = live.size} := Id.run do
  if results.isEmpty then return none
  let ending ← match op with
    | .endLoans slots => pure slots
    | .drop i => pure [i]
    | _ => return none
  let mut updated : Option {out : Live // out.size = live.size} := none
  for i in results do
    let parents := live[i]!.parents
    if parents.any ending.contains then
      if let first :: rest := remainingParents live ending parents then
        let prior := updated.getD ⟨live, rfl⟩
        updated := some ⟨prior.val.set! i (.fromOrigins first rest), by simpa [Array.set!] using prior.property⟩
  return updated

namespace Check.Flow

structure Payload where
  live : Live
  occupancy : Occupancy
  cleanup : Occupancy
  loans : PlaceLoans

abbrev Edge := Nat × Payload
abbrev Tables (α : Type) := Array (Option Live) × Array (Option α)
abbrev Summary (α : Type) := Nat → Live → Occupancy → Occupancy → α

def countTargets (code : Array Instr) (counts : Array Nat) (ins : Instr) :=
  let targets := ins.successors
  let out := targets.foldl (fun rows dst => rows.modify dst (·+1)) counts
  -- Refusal runs first. A back edge on that path can queue a newer
  -- success before the old one is visited, even with just one predecessor.
  match targets with
  | [yes,no] => if code[no]? matches some (.jump _) | some (.step ..) then out.modify yes (·+1) else out
  | _ => out

def predecessors (code : Array Instr) :=
  let counts := code.foldl (countTargets code) (Array.replicate code.size 0)
  if code.isEmpty then counts else counts.modify 0 (·+1)

structure Config where
  code : Array Instr
  slots : Array Slot
  scope : TransferScope
  places : Option Places
  returnedWindows : List Nat
  loanStates : Bool
  mutableWindows : Bool
  predecessors : Array Nat
  materialize : Bool
  possible : Nat → Op → Bool

def setup (p : Program) (d : Proc) (code : Array Instr) (slots : Array Slot)
    (withoutErr : Std.HashSet String) (plan : CallFrame.Plan) (materialize : Bool) : Config :=
  let mayRefuse := d.mayRefuse withoutErr.contains
  let vacancies := VacantSuffix.analyze code plan mayRefuse
  { code, slots, materialize
    scope := ⟨p,d,(slots[·]!),LoanLiveness.bindingSites p d code⟩
    places := Places.ofSlots slots
    returnedWindows := d.args.zipIdx.filterMap fun (arg,i) =>
      if arg.ty.isWindow && arg.origins.isSome then some i else none
    loanStates := slots.any fun slot => !slot.ty.isScalar
    mutableWindows := slots.any (fun slot => !slot.live && slot.ty.isExclusiveView)
    predecessors := predecessors code
    possible := VacantSuffix.possible vacancies }

def initial (c : Config) (entry : Live) : Edge :=
  let bits := occupancyOf entry
  let loans := if c.loanStates then PlaceLoans.ofState c.places c.slots entry else {}
  (0,⟨entry,bits,bits,loans⟩)

def empty (size : Nat) : Tables α := (Array.replicate size none, Array.replicate size none)

@[inline] def retains (c : Config) (pc : Nat) := c.materialize || c.predecessors[pc]! > 1

/-- The stored input at a join is the incoming state before any window
    retires. A repeated input that gives the same join stops here. -/
@[inline] def enter (c : Config) (pc : Nat) (prior : Option Live) (incoming : Payload) : Result (Option Payload) := do
  let some old := prior | return some incoming
  let some joined ← c.scope.decl.atInstruction pc (joinLive c.slots old incoming.live) | return none
  let occupancy := occupancyOf joined
  let cleanup := if c.places.isSome then occupancyOf joined true else occupancy
  let loans := if c.loanStates then PlaceLoans.ofState c.places c.slots joined else incoming.loans
  return some ⟨joined,occupancy,cleanup,loans⟩

/-- Retire intermediate descriptors before forming the snapshot or
    sending either successor. -/
@[inline] def promote (c : Config) (ins : Instr) (input : Payload) : Payload :=
  match ins with
  | .step op .. =>
    match retireWindows c.returnedWindows input.live op with
    | some s => { input with live := s.val, loans := PlaceLoans.ofState c.places c.slots s.val }
    | none => input
  | _ => input

theorem promote_width (c : Config) (ins : Instr) (input : Payload) :
    (promote c ins input).live.size = input.live.size := by
  unfold promote
  split
  · split
    · rename_i v _
      exact v.property
    · rfl
  · rfl

@[inline] def access (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) : Result Unit := do
  let d := c.scope.decl
  if let some ps := c.places then d.atInstruction pc (checkPlaceAccess c.scope pc ps s loans op)
  -- Reference reconciles typed storage immediately before ending the
  -- whole loan group. Children in that group still retain the view.
  if c.mutableWindows && !(op matches .returnOctets ..) then
    let inputs := op.foldOperands [] (fun xs role i => match role with
      | .read | .update | .address | .actual => i :: xs
      | _ => xs) (fun xs _ => xs)
    for i in inputs do
      if loans.mutableRoots.contains i then
        let note := c.scope.loanNote pc s (fun j st => c.slots[j]!.ty.isExclusiveView && st.retains i)
        d.atInstruction pc (throw s!"'{c.slots[i]!.name}' has a live mutable window{note}")

def outcomes (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) : Result (Live × Live) := do
  access c pc s loans op
  let d := c.scope.decl
  let held := if c.loanStates then loans.roots.contains else fun _ => false
  let (onYes,onNo) ← d.atInstruction pc (transfer c.scope pc held s op)
  -- A failed window preflight hasn't transferred any arguments. The shared
  -- refusal edge must admit both that state and the callee's declared exit.
  match op with
  | .call _ _ _ (_ :: _) =>
    let joined ← d.atInstruction pc ((joinLive c.slots s onNo).mapError (fun e => "window preflight and call refusal: " ++ e))
    return (onYes,joined.getD s)
  | _ => return (onYes,onNo)

@[inline] def child (c : Config) (input : Payload) (op : Op) (next : Live) : Payload :=
  let ⟨s,occupancy,cleanup,loans⟩ := input
  let bits := afterOccupancy occupancy next op
  let loans := if c.loanStates then loans.after c.places c.slots s next op else loans
  ⟨next,bits,(if c.places.isSome then afterOccupancy cleanup next op true else bits),loans⟩

/-- Push the feasible continuations directly onto the remaining worklist.
    The refusal is processed before the success. -/
def emit (c : Config) (pc : Nat) (input : Payload) (rest : List Edge) : Result (List Edge) := do
  let d := c.scope.decl
  match c.code[pc]! with
  | .ret ok =>
    d.atInstruction pc (checkReturn d input.live ok)
    return rest
  | .fault => return rest
  | .jump dst => return (dst,input) :: rest
  | .step op yes no =>
    let (onYes,onNo) ← outcomes c pc input.live input.loans op
    let work := (yes,child c input op onYes) :: rest
    if c.possible pc op then
      -- Report an illegal propagated exit at its operation.
      if d.body[pc]!.words.getLast? == some refusalLabel && (c.code[no]? matches some (.ret false)) then
        d.atInstruction pc ((checkReturn d onNo false).mapError fun e =>
          s!"{e} when '?' returns err from procedure '{d.name}'")
      return (no,child c input op onNo) :: work
    return work

def visit (c : Config) (summary : Summary α) : Analysis.Worklist.Visitor Edge (Tables α) :=
  fun (pc,incoming) rest (seen,snapshots) => do
    let some joined ← enter c pc seen[pc]! incoming | return (rest,seen,snapshots)
    let seen := if retains c pc then seen.set! pc (some joined.live) else seen
    let current := promote c c.code[pc]! joined
    let rows := snapshots.set! pc (some (summary pc current.live current.occupancy current.cleanup))
    let more ← emit c pc current rest
    return (more,seen,rows)

/-- A successful visit either leaves the tables untouched or emits
    successors of the promoted state. The input table records the
    join before retirement and the observation records it afterwards. -/
theorem visit_iff (c : Config) (summary : Summary α) (pc : Nat) (incoming : Payload) (rest : List Edge)
    (seen : Array (Option Live)) (snapshots : Array (Option α)) (pending : List Edge) (out : Tables α) :
    visit c summary (pc,incoming) rest (seen,snapshots) = .ok (pending,out) ↔
      (enter c pc seen[pc]! incoming = .ok none ∧ rest = pending ∧ (seen,snapshots) = out) ∨
      ∃ joined, enter c pc seen[pc]! incoming = .ok (some joined) ∧
        let current := promote c c.code[pc]! joined
        emit c pc current rest = .ok pending ∧
          (if retains c pc then seen.set! pc (some joined.live) else seen,
            snapshots.set! pc (some (summary pc current.live current.occupancy current.cleanup))) = out := by
  unfold visit
  cases h : enter c pc seen[pc]! incoming with
  | error _ => simp [h,bind,Except.bind]
  | ok value =>
    cases value with
    | none => simp [h,bind,Except.bind,pure,Except.pure]
    | some joined =>
      cases e : emit c pc (promote c c.code[pc]! joined) rest <;>
        simp [h,e,bind,Except.bind,pure,Except.pure]

def walkStates (p : Program) (d : Proc) (code : Array Instr) (withoutErr : Std.HashSet String)
    (plan : CallFrame.Plan) (summary : Summary α) (materialize : Bool) : Result (Tables α) := do
  let slots := d.slots.toArray
  let entry ← slots.mapM (entrySlot d)
  let c := setup p d code slots withoutErr plan materialize
  Analysis.Worklist.run [initial c entry] (empty code.size) (visit c summary)

/-- A successful source pass gives the exact initial inputs and a
    derivation of every popped edge, in order. Both the memoized
    inputs and the snapshots are those returned by the visitor. -/
theorem walkStates_iff :
    walkStates p d code quiet plan summary materialize = .ok out ↔
    let slots := d.slots.toArray
    let c := setup p d code slots quiet plan materialize
    ∃ entry history, slots.mapM (entrySlot d) = .ok entry ∧
      Analysis.Worklist.Run (visit c summary) [initial c entry] (empty code.size) history (.ok out) := by
  unfold walkStates
  cases h : d.slots.toArray.mapM (entrySlot d) <;>
    simp [h,bind,Except.bind,Analysis.Worklist.accepts_iff]

end Check.Flow

def Check.flowStates (p : Program) (d : Proc) (code : Array Instr)
    (withoutErr : Std.HashSet String := {}) (plan : CallFrame.Plan := {}) : Result (Array (Option Live)) := do
  return (← Flow.walkStates p d code withoutErr plan (fun _ _ _ _ => ()) true).1

private structure Snapshot where
  cleanup : Occupancy
  occupied : Occupancy
  forgets : List Ty

private def collectForgets (rows : Array (Option Snapshot)) : List (Nat × Ty) := Id.run do
  let mut forgets := #[]
  let mut known : Std.HashSet Ty := {}
  for h : pc in [:rows.size] do
    for ty in (rows[pc].map (·.forgets)).getD [] do
      unless known.contains ty do
        known := known.insert ty
        forgets := forgets.push (pc,ty)
  return forgets.toList

def Check.flow (p : Program) (d : Proc) (code : Array Instr)
    (withoutErr : Std.HashSet String := {}) (plan : CallFrame.Plan := {}) : Result (Cleanup × Array Occupancy × List (Nat × Ty)) := do
  -- At a fault, registers that were moved are vacant and must not be dropped.
  -- At a faulting call, the callee handles the transferred arguments itself.
  let slots := d.slots.toArray
  let owners := Check.ownerOrder d slots
  let conditional := d.slots.zipIdx.filterMap fun (s,i) =>
    if (s.ty matches .var _) || s.derivedForget.any (!·.isEmpty) then some (i,s.ty) else none
  let capture : Nat → Live → Occupancy → Occupancy → Snapshot := fun pc states occupancy cleanup => Id.run do
    let ins := code[pc]!
    let written := fun i => match ins with
      | .step op .. => op.foldOperands false (fun used role k => used || (role == IR.Role.write && k == i)) (fun used _ => used)
      | _ => false
    let obligations := conditional.filterMap fun (i,ty) =>
      if states[i]! == .maybeScalar || (states[i]!.present == some true &&
          (written i || (i ≥ d.args.length && (ins matches .ret _)))) then some ty else none
    return ⟨cleanup,occupancy,obligations⟩
  let (_,snapshot) ← Flow.walkStates p d code withoutErr plan capture false
  let occupied := snapshot.map fun s => (s.map (·.occupied)).getD (.narrow 0)
  let cleanup := if slots.any (·.placeHome.isSome) then
    snapshot.map (fun s => (s.map (·.cleanup)).getD (.narrow 0)) else occupied
  return (.masks owners cleanup,occupied,collectForgets snapshot)

end Vive.Core
