import Vive.Core.Requirements.Structural
import Vive.Core.Check.SlotEffects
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

private def joinDifferent (slots : Array Slot) (i : Nat) (old incoming : SlotState) : Result SlotState := do
  if let .borrowed parent _ := old then
    if incoming.origin? == some parent then return .borrowed parent
  let slot := slots[i]!
  if slot.ty.isLoan then
    if let some joined := old.joinReads? incoming slots.size then return joined
  unless slot.canForget do throw s!"different ownership states for '{slot.name}' at join"
  return .maybeScalar

/-- `none` means that the incoming state leaves the previous join unchanged. -/
private def joinLive (slots : Array Slot) (old incoming : Live) : Result (Option Live) := do
  let mut result := old
  let mut changed := false
  for i in [:slots.size] do
    let previous := old[i]!
    let next := incoming[i]!
    if previous != next then
      let joined ← joinDifferent slots i previous next
      if previous != joined then
        result := result.set! i joined
        changed := true
  return if changed then some result else none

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
private def retireWindows (results : List Nat) (live : Live) (op : Op) : Option Live := Id.run do
  if results.isEmpty then return none
  let ending ← match op with
    | .endLoans slots => pure slots
    | .drop i => pure [i]
    | _ => return none
  let mut updated := none
  for i in results do
    let parents := live[i]!.parents
    if parents.any ending.contains then
      if let first :: rest := remainingParents live ending parents then
        updated := some ((updated.getD live).set! i (.fromOrigins first rest))
  return updated

/-- Finish each edge before recursing. A monadic while-loop around the
    transfer logic below retains a continuation per visited edge. -/
private partial def walkEdges (pending : List β) (state : α)
    (visit : β → List β → α → Result (List β × α)) : Result α := do
  let edge :: rest := pending | return state
  let (work, next) ← visit edge rest state
  walkEdges work next visit

/-- At a join, affine occupancy and exact scoped positions must agree. A
    shared reference or slice retains the union of its possible parents. -/
private def walkStates (p : Program) (d : Proc) (code : Array Instr) (withoutErr : Std.HashSet String)
    (plan : CallFrame.Plan) (summarize : Nat → Live → Occupancy → Occupancy → α) (materialize : Bool) :
    Result (Array (Option Live) × Array (Option α)) := do
  let slots := d.slots.toArray
  let entry ← slots.mapM (entrySlot d)
  let mut predecessorCount := Array.replicate code.size 0
  for ins in code do
    let successors := ins.successors
    for dst in successors do predecessorCount := predecessorCount.modify dst (·+1)
    -- Refusal runs first. A back edge on that path can queue a newer
    -- success before the old one is visited, even with just one predecessor.
    if let [yes,no] := successors then
      if code[no]? matches some (.jump _) | some (.step ..) then
        predecessorCount := predecessorCount.modify yes (·+1)
  if !code.isEmpty then predecessorCount := predecessorCount.modify 0 (·+1)
  let loanStates := slots.any fun s => !s.ty.isScalar
  let scope : TransferScope := ⟨p,d,(slots[·]!),LoanLiveness.bindingSites p d code⟩
  let places := Places.ofSlots slots
  let entryBits := occupancyOf entry
  let entryLoans := if loanStates then PlaceLoans.ofState places slots entry else {}
  let returnedWindows := d.args.zipIdx.filterMap fun (arg,i) =>
    if arg.ty.isWindow && arg.origins.isSome then some i else none
  let mutableWindows := slots.any (fun slot => !slot.live && slot.ty.isExclusiveView)
  let vacancies := VacantSuffix.analyze code plan
  let initial := (Array.replicate code.size (none : Option Live), Array.replicate code.size (none : Option α))
  walkEdges [(0,entry,entryBits,entryBits,entryLoans)] initial fun
      (pc,incoming,incomingOccupancy,incomingCleanup,incomingLoans) rest (states,observations) => do
    let mut seen := states
    let mut snapshots := observations
    let mut work := rest
    let mut s := incoming
    let mut occupancy := incomingOccupancy
    let mut cleanup := incomingCleanup
    let mut loans := incomingLoans
    if let some old := seen[pc]! then
      let some joined ← d.atInstruction pc (joinLive slots old incoming)
        | return (work,seen,snapshots)
      s := joined
      occupancy := occupancyOf joined
      cleanup := if places.isSome then occupancyOf joined true else occupancy
      if loanStates then loans := PlaceLoans.ofState places slots joined
    if materialize || predecessorCount[pc]! > 1 then seen := seen.set! pc (some s)
    if let .step op .. := code[pc]! then
      if let some promoted := retireWindows returnedWindows s op then
        s := promoted
        loans := PlaceLoans.ofState places slots s
    snapshots := snapshots.set! pc (some (summarize pc s occupancy cleanup))
    match code[pc]! with
    | .ret ok => d.atInstruction pc (checkReturn d s ok)
    | .fault => pure ()
    | .jump dst => work := (dst,s,occupancy,cleanup,loans) :: work
    | .step op yes no =>
      if let some ps := places then d.atInstruction pc (checkPlaceAccess scope pc ps s loans op)
      -- Reference reconciles typed storage immediately before ending the
      -- whole loan group. Children in that group still retain the view.
      if mutableWindows && !(op matches .returnOctets ..) then
        let inputs := op.foldOperands [] (fun xs role i => match role with
          | .read | .update | .address | .actual => i :: xs
          | _ => xs) (fun xs _ => xs)
        for i in inputs do
          if loans.mutableRoots.contains i then
            let note := scope.loanNote pc s (fun j st => slots[j]!.ty.isExclusiveView && st.retains i)
            d.atInstruction pc (throw s!"'{slots[i]!.name}' has a live mutable window{note}")
      let held := if loanStates then loans.roots.contains else fun _ => false
      let (onYes, onNo) ← d.atInstruction pc (transfer scope pc held s op)
      -- A failed window preflight hasn't transferred any arguments. The shared
      -- refusal edge must admit both that state and the callee's declared exit.
      let onNo ← match op with
        | .call _ _ _ (_ :: _) => do
          let joined ← d.atInstruction pc ((joinLive slots s onNo).mapError
            (fun e => "window preflight and call refusal: " ++ e))
          pure (joined.getD s)
        | _ => pure onNo
      let yesBits := afterOccupancy occupancy onYes op
      let yesLoans := if loanStates then loans.after places slots s onYes op else loans
      work := (yes,onYes,yesBits,(if places.isSome then afterOccupancy cleanup onYes op true else yesBits),yesLoans) :: work
      -- A direct call with no windows enters its callee unconditionally.
      -- Faults unwind the stack separately from an ordinary return err.
      let canRefuse := match op with
        | .joinStart => !d.body[pc]!.totalFork
        | .call name _ _ [] => !withoutErr.contains name
        | _ => op.canTakeFailure
      if canRefuse && !vacancies.any (·.provesPut pc op) then
        -- Report an illegal propagated exit at its operation, not another site's shared return.
        if d.body[pc]!.words.getLast? == some refusalLabel && (code[no]? matches some (.ret false)) then
          d.atInstruction pc ((checkReturn d onNo false).mapError fun e =>
            s!"{e} when '?' returns err from procedure '{d.name}'")
        let noBits := afterOccupancy occupancy onNo op
        let noLoans := if loanStates then loans.after places slots s onNo op else loans
        work := (no,onNo,noBits,(if places.isSome then afterOccupancy cleanup onNo op true else noBits),noLoans) :: work
    return (work,seen,snapshots)

/-- Ordinary direct calls whose checked bodies have no refusal exit.
    Replaying the flow analysis uses the same fact as source admission. -/
def Checked.withoutErr (program : Checked) : Std.HashSet String :=
  program.procs.foldl (init := {}) fun names p =>
    if p.decl.linkageOrigin.isNone && p.decl.withoutRefusal p.code then names.insert p.decl.name else names

def Check.flowStates (p : Program) (d : Proc) (code : Array Instr)
    (withoutErr : Std.HashSet String := {}) (plan : CallFrame.Plan := []) : Result (Array (Option Live)) := do
  return (← walkStates p d code withoutErr plan (fun _ _ _ _ => ()) true).1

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
    (withoutErr : Std.HashSet String := {}) (plan : CallFrame.Plan := []) : Result (Cleanup × Array Occupancy × List (Nat × Ty)) := do
  -- At a fault, registers that were moved are vacant and must not be dropped.
  -- At a faulting call, the callee handles the transferred arguments itself.
  let owners := d.slots.zipIdx.reverse.filterMap fun (slot, i) =>
    if slot.ty.owns then some i else none
  let slots := d.slots.toArray
  let owners := if slots.any (·.placeHome.isSome) then
    let addresses := Slot.addresses slots
    owners.mergeSort (fun a b => compare addresses[a]! addresses[b]! != .lt)
    else owners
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
  let (_,snapshot) ← walkStates p d code withoutErr plan capture false
  let occupied := snapshot.map fun s => (s.map (·.occupied)).getD (.narrow 0)
  let cleanup := if slots.any (·.placeHome.isSome) then
    snapshot.map (fun s => (s.map (·.cleanup)).getD (.narrow 0)) else occupied
  return (.masks owners cleanup,occupied,collectForgets snapshot)

end Vive.Core
