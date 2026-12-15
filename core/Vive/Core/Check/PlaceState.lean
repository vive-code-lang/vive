-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LoanNames
import Vive.Core.Check.PlaceLoans

namespace Vive.Core.Check

/-- Fixed inputs shared across an entire procedure's ownership transfers. -/
structure TransferScope where
  program : Program
  decl : Proc
  slot : Nat → Slot
  bindingSites : (pc holder : Nat) → List String := fun _ _ => []
  names : LoanNames decl := {}

def TransferScope.slotLabel (scope : TransferScope) (i : Nat) : String :=
  let slot := (scope.slot i).name
  (scope.decl.sourceSlots.lookup slot).getD slot

/-- A single binding can obtain a field reference and an element loan
    before issuing the view the caller holds. Report that last reader. -/
private def TransferScope.finishLoan (scope : TransferScope) (states : Array SlotState)
    (pc holder : Nat) : String := Id.run do
  let sites := scope.bindingSites pc holder
  let mut held := holder
  if !sites.isEmpty then
    for _ in [:states.size] do
      let some next := states.findIdx? (·.retains held) | break
      unless scope.bindingSites pc next == sites do break
      held := next
  let origin := match sites with
    | [] => ""
    | [site] => s!" (bound at {site})"
    | sites => s!" (possible bindings at {String.intercalate ", " sites})"
  return s!". Finish using '{scope.slotLabel held}'{origin} before this operation"

/-- Find the first blocking loan and where it was bound. Lookup runs
    only after the indexed permission check fails. -/
def TransferScope.blockingLoan? (scope : TransferScope) (pc : Nat) (states : Array SlotState)
    (blocks : Nat → SlotState → Bool) : Option (SlotState × String) := Id.run do
  for h : i in [:states.size] do
    if blocks i states[i] then return some (states[i],scope.finishLoan states pc i)
  return none

def TransferScope.loanNote (scope : TransferScope) (pc : Nat) (states : Array SlotState)
    (blocks : Nat → SlotState → Bool) : String :=
  ((scope.blockingLoan? pc states blocks).map Prod.snd).getD ""

def inPlace (slot : Nat → Slot) : Op → Bool
  | .pack root fields | .unpack root fields => partition slot root fields
  | _ => false

def placeOperands (op : Op) := op.foldOperands [] (fun xs role i => (role,i) :: xs) (fun xs _ => xs)

def checkPlaceLoan (scope : TransferScope) (pc : Nat) (ps : Places)
    (states : Array SlotState) (loans : PlaceLoans) (i : Nat) : Result Unit := do
  if loans.overlaps ps i then
    if let some holder := states.findIdx? (fun s => s.parents.any (ps.overlaps i)) then
      let other := (states[holder]!.parents.find? (ps.overlaps i)).get!
      throw s!"'{(scope.slot i).name}' overlaps a live loan of '{(scope.slot other).name}'{scope.finishLoan states pc holder}"

def checkPlaceOperands (scope : TransferScope) (ps : Places) (touched : List (IR.Role × Nat)) (i : Nat) : Result Unit :=
  match touched.find? (fun (_,j) => ps.overlaps i j) with
  | some (_,other) => .error s!"overlapping places '{(scope.slot i).name}' and '{(scope.slot other).name}'"
  | none => .ok ()

/-- Distinct slots with distinct labels and no touched ancestors cannot
    overlap. Preserve the original peer order if any pair needs inspection. -/
def Places.peers (ps : Places) (touched : List (IR.Role × Nat)) : List (IR.Role × Nat) :=
  -- A single changed operand needs only one scan.
  let afterFirst := (touched.dropWhile fun a => !Flow.changed a.1).tail
  if !afterFirst.any (fun a => Flow.changed a.1) then touched else
    let labels := touched.foldl (init := Std.HashMap.emptyWithCapacity touched.length)
      fun table (_,i) => table.insert (ps.label i) i
    let isolated := touched.all fun operand =>
      let path := ps.path operand.2
      labels[path.head!]? == some operand.2 && !path.tail.any labels.contains
    if isolated then [] else touched

def checkPlaceAccess (scope : TransferScope) (pc : Nat) (ps : Places)
    (states : Array SlotState) (loans : PlaceLoans) (op : Op) : Result Unit := do
  if inPlace scope.slot op then return
  let touched := placeOperands op
  let peers := ps.peers touched
  for (role,i) in touched do
    if !Flow.changed role then continue
    checkPlaceLoan scope pc ps states loans i
    checkPlaceOperands scope ps peers i

end Vive.Core.Check
