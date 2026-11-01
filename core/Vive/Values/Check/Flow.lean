import Vive.Values.Check.Effects
import Vive.Values.SourceScope
import Vive.Values.VacantSuffix

/-! Propagate slot states through the control flow of a checked procedure. -/
namespace Vive.Values

open Check

/-- A standalone final `?` branches to an ordinary refusal. Share one return
    block, including an existing source `return err` when one is present. -/
def Check.expandRefusals (d : Proc) : Proc := Id.run do
  let propagates := fun (line : Line) => line.words.getLast? == some "?"
  let some first := d.body.find? propagates | return d
  let target := d.body.findIdx? (·.words == ["return", "err"])
  let body := d.body.map fun line => if propagates line then
    { line with words := line.words.dropLast ++ ["else", refusalLabel] } else line
  return { d with
    labels := (refusalLabel, target.getD d.body.size) :: d.labels
    body := if target.isSome then body else body.push { location := first.location, words := ["return", "err"] } }

private def joinDifferent (slots : Array Slot) (i : Nat) (old incoming : SlotState) : Result SlotState := do
  if let .borrowed parent _ := old then
    if incoming.origin? == some parent then return .borrowed parent
  let slot := slots[i]!
  if slot.ty matches .ref _ | .slice _ then
    if let some joined := old.joinReads? incoming slots.size then return joined
  unless slot.ty.isScalar do throw s!"different ownership states for '{slot.name}' at join"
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
  if let some root := slot.loanFrom then return ← declaredLoan d slot (← slotIndex d root)
  return .live

/-- At a join, affine occupancy and exact scoped positions must agree. A
    shared reference or slice retains the union of its possible parents. -/
partial def Check.flowStates (p : Program) (d : Proc) (code : Array Instr)
    (withoutErr : Std.HashSet String := {}) : Result (Array (Option Live)) := do
  let slots := d.slots.toArray
  let entry ← slots.mapM (entrySlot d)
  let mut seen : Array (Option Live) := Array.replicate code.size none
  let mut work := [(0, entry)]
  let vacancies := VacantSuffix.analyze code
  while !work.isEmpty do
    let (pc, incoming) := work.head!
    work := work.tail!
    let mut s := incoming
    if let some old := seen[pc]! then
      let some joined ← d.atInstruction pc (joinLive slots old incoming) | continue
      s := joined
    seen := seen.set! pc (some s)
    match code[pc]! with
    | .ret ok => d.atInstruction pc (checkReturn d s ok)
    | .fault => pure ()
    | .jump dst => work := (dst, s) :: work
    | .step op yes no =>
      let (onYes, onNo) ← d.atInstruction pc (effect p d s op)
      -- A failed window preflight hasn't transferred any arguments. The shared
      -- refusal edge must admit both that state and the callee's declared exit.
      let onNo ← match op with
        | .call _ _ _ (_ :: _) => do
          let joined ← d.atInstruction pc ((joinLive slots s onNo).mapError
            (fun e => "window preflight and call refusal: " ++ e))
          pure (joined.getD s)
        | _ => pure onNo
      work := (yes, onYes) :: work
      -- A direct call with no windows enters its callee unconditionally.
      -- Faults unwind the stack separately from an ordinary return err.
      let canRefuse := match op with
        | .joinStart => !d.body[pc]!.totalFork
        | .call name _ _ [] => !withoutErr.contains name
        | _ => op.canTakeFailure
      if canRefuse && !vacancies.any (·.provesPut pc op) then
        -- Report an illegal propagated exit at its operation, not another site's shared return.
        if d.body[pc]!.words.getLast? == some refusalLabel then
          d.atInstruction pc ((checkReturn d onNo false).mapError fun e =>
            s!"{e} when '?' returns err from procedure '{d.name}'")
        work := (no, onNo) :: work
  return seen

def Check.flow (p : Program) (d : Proc) (code : Array Instr)
    (withoutErr : Std.HashSet String := {}) : Result (Array (List Nat) × Array Nat) := do
  let seen ← flowStates p d code withoutErr
  -- At a fault, registers that were moved are vacant and must not be dropped.
  -- At a faulting call, the callee handles the transferred arguments itself.
  let owners := d.slots.zipIdx.reverse.filterMap fun (slot, i) =>
    if slot.ty.owns then some i else none
  let unwind := seen.map fun state => match state with
    | none => []
    | some live => owners.filter (fun i => live[i]!.present == some true)

  let occupied := seen.map fun state => Id.run do
    let some live := state | return 0
    let mut bits := 0
    for i in [:live.size] do
      if live[i]!.present == some true then bits := bits ||| (1 <<< i)
    return bits
  return (unwind, occupied)

end Vive.Values
