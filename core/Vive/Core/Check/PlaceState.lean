-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands
import Vive.Core.Loans

namespace Vive.Core.Check

/-- Opening or joining the fields in their original home changes the logical
    partition. A reference into that home continues to see the same object. -/
def partition (slot : Nat → Slot) (root : Nat) (members : List Nat) : Bool :=
  !members.isEmpty && members.zipIdx.all fun (i,j) => (slot i).placeHome == some (root,j)

/-- Each field overlaps precisely its ancestors and descendants. Walking one
    already-built parent chain per field avoids comparing unrelated siblings. -/
def overlaps (slots : Array Slot) : Array (List Nat) := Id.run do
  unless slots.any (·.placeHome.isSome) do return #[]
  let mut result := Array.replicate slots.size []
  let mut ancestors := Array.replicate slots.size []
  for (s,i) in slots.toList.zipIdx do
    let some (parent,_) := s.placeHome | continue
    let chain := parent :: ancestors[parent]!
    ancestors := ancestors.set! i chain
    result := result.set! i chain
    for j in chain do result := result.modify j (i :: ·)
  return result

def checkPlaceAccess (aliases : Array (List Nat)) (slots : Array Slot)
    (states : Array SlotState) (op : Op) : Result Unit := do
  if aliases.isEmpty then return
  match op with
  | .pack root fields | .unpack root fields => if partition (slots[·]!) root fields then return
  | _ => pure ()
  let touched := op.foldOperands [] (fun xs role i => (role,i) :: xs) (fun xs _ => xs)
  for (role,i) in touched do
    if role matches .read | .address then continue
    for other in aliases[i]! do
      if SlotState.hasLoan states other then throw s!"'{slots[i]!.name}' overlaps a live loan of '{slots[other]!.name}'"
      if touched.any (·.2 == other) then throw s!"overlapping places '{slots[i]!.name}' and '{slots[other]!.name}'"

end Vive.Core.Check
