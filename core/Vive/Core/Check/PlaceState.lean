-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands
import Vive.Core.Loans

namespace Vive.Core.Check

/-- Opening or joining the fields in their original home changes the logical
    partition. A reference into that home continues to see the same object. -/
def partition (slot : Nat → Slot) (root : Nat) (members : List Nat) : Bool :=
  !members.isEmpty && members.zipIdx.all fun (i,j) => (slot i).placeHome == some (root,j)

/-- Containment in the projection forest is exactly ancestor/descendant overlap. -/
structure Places where
  first : Array Nat
  stop : Array Nat

def Places.ofSlots (slots : Array Slot) : Option Places := Id.run do
  unless slots.any (·.placeHome.isSome) do return none
  let mut children := Array.replicate slots.size ([] : List Nat)
  let mut work := []
  for (s,i) in slots.toList.zipIdx do
    if let some (parent,_) := s.placeHome then
      children := children.modify parent (i :: ·)
    else work := (i,false) :: work
  let mut order := 0
  let mut first := Array.replicate slots.size 0
  let mut stop := Array.replicate slots.size 0
  while true do
    let (i,leaving) :: rest := work | break
    if leaving then
      stop := stop.set! i order
      work := rest
    else
      first := first.set! i order
      order := order+1
      work := children[i]!.foldl (fun xs c => (c,false) :: xs) ((i,true) :: rest)
  return some ⟨first,stop⟩

private def Places.overlaps (ps : Places) (a b : Nat) : Bool :=
  a != b && ps.first[a]! < ps.stop[b]! && ps.first[b]! < ps.stop[a]!

def checkPlaceAccess (ps : Places) (slots : Array Slot)
    (states : Array SlotState) (op : Op) : Result Unit := do
  match op with
  | .pack root fields | .unpack root fields => if partition (slots[·]!) root fields then return
  | _ => pure ()
  let touched := op.foldOperands [] (fun xs role i => (role,i) :: xs) (fun xs _ => xs)
  for (role,i) in touched do
    if role matches .read | .address then continue
    for st in states do
      let roots := match st with
        | .loan origin => origin.roots
        | .child owner _ => [owner]
        | .partitioned origins _ => origins
        | _ => []
      if let some other := roots.find? (ps.overlaps i) then
        throw s!"'{slots[i]!.name}' overlaps a live loan of '{slots[other]!.name}'"
    if let some (_,other) := touched.find? (fun (_,j) => ps.overlaps i j) then
      throw s!"overlapping places '{slots[i]!.name}' and '{slots[other]!.name}'"


end Vive.Core.Check
