-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.Check.Live
import Vive.Core.IR.Declarations
import Vive.Core.IR.Cleanup
import Vive.Core.Check.Flow.Operands

/-! Construct the occupancy and exceptional cleanup masks recorded at a
    source flow site. Incremental updates visit the affected operands. -/
namespace Vive.Core.Check

/-- Destruction order for whole owners, including projected homes. -/
@[inline] def ownerOrder (d : Proc) (slots : Array Slot) : List Nat :=
  let owners := Analysis.Indexed.filterMapRev d.slots fun (slot,i) =>
    if slot.ty.owns then some i else none
  if slots.any (·.placeHome.isSome) then
    let addresses := Slot.addresses slots
    owners.mergeSort (fun a b => compare addresses[a]! addresses[b]! != .lt)
  else owners

namespace Flow

@[inline] def bit (includePartitions : Bool) (s : SlotState) : Bool :=
  (inline s.present).getD false || (includePartitions && (s matches .partitioned _ true))

def Agrees (partitions : Bool) (mask : Occupancy) (s : Live) := ∀ i, mask.contains i = bit partitions s[i]!

@[inline] def shiftIn (p : Bool) (slot : SlotState) (bits : UInt64) :=
  bits <<< 1 ||| (if bit p slot then 1 else 0)

/-- The first slot supplies the low bit. Missing high slots in the last word stay zero. -/
def occupancyWord (live : Live) (includePartitions : Bool) (start : Nat) : UInt64 :=
  live.foldr (shiftIn includePartitions) 0 (start + 64) start

def occupancyOf (live : Live) (includePartitions := false) : Occupancy :=
  if live.size ≤ 64 then .narrow (occupancyWord live includePartitions 0).toNat
  else .wide <| Id.run do
    let mut words : Std.TreeMap Nat UInt64 := {}
    for i in [:(live.size + 63) / 64] do
      let bits := occupancyWord live includePartitions (64 * i)
      words := if bits == 0 then words else words.insert i bits
    return words

/-- A primitive can change occupancy only at its destination, transferred
    actuals or an explicitly cleared slot. Bulk cleanup visits the frame. -/
def afterOccupancy (before : Occupancy) (state : Live) (op : Op) (includePartitions := false) : Occupancy :=
  if refreshAll op then occupancyOf state includePartitions else
    op.foldOperands before (fun current role i =>
      if changed role then current.set i (bit includePartitions state[i]!) else current)
      (fun current _ => current)

structure Snapshot where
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

def conditions (d : Proc) :=
  Analysis.Indexed.filterMap d.slots fun (s,i) =>
    if (s.ty matches .var _) || s.derivedForget.any (!·.isEmpty) then some (i,s.ty) else none

def capture (arity : Nat) (code : Array Instr) (conditional : List (Nat × Ty))
    (pc : Nat) (states : Live) (occupancy cleanup : Occupancy) : Snapshot := Id.run do
  let ins := code[pc]!
  let written := fun i => match ins with
    | .step op .. => op.foldOperands false (fun used role k => used || (role == IR.Role.write && k == i)) (fun used _ => used)
    | _ => false
  let obligations := conditional.filterMap fun (i,ty) =>
    if states[i]! == .maybeScalar || (states[i]!.present == some true &&
        (written i || (i ≥ arity && (ins matches .ret _)))) then some ty else none
  return ⟨cleanup,occupancy,obligations⟩

abbrev Report := Cleanup × Array Occupancy × List (Nat × Ty)

/-- An exceptional call releases the untransferred owners in the caller's
    frame. A partitioned resource needs cleanup in its original home. -/
def report (d : Proc) (snapshot : Array (Option Snapshot)) : Report :=
  let slots := d.slots.toArray
  let owners := ownerOrder d slots
  let occupied := snapshot.map fun s => (s.map (·.occupied)).getD (.narrow 0)
  let cleanup := if slots.any (·.placeHome.isSome) then
    snapshot.map (fun s => (s.map (·.cleanup)).getD (.narrow 0)) else occupied
  (.masks owners cleanup,occupied,collectForgets snapshot)

end Flow
end Vive.Core.Check
