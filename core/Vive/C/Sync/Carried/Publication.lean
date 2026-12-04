-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Representation

/-! Read the live typed parameter frame from the physical C return. Consumed arguments are absent in the typed frame. A handle occupies one record field, a guard pairs its handle with the emptied carrier, and a recovered payload is interpreted using the caller’s representation function. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}
variable {e : Choices} {s : Scenario} {old : Buf} {bytes : UInt64}
open Core.Reference (Value Memory)
open Core.Reference.Library.SharedCell (full handle guardValue)
variable {view : α → Value}

private def guard_ (xs : Frame UInt64 α) := do
  let k ← readNum xs 1
  let b ← readDesc xs 2
  guard (b.len == 0 && b.cap == 1)
  return guardValue k

def visible (view : α → Value) (out : Exit UInt64 α) (r : Role) : Core.Reference.Slots :=
  let xs := out.slots
  let handle_ := fun i => (readNum xs i).map handle
  let item_ := fun i => (readItem xs i).map view
  let ok := out.status == .success
  match r with
  | .create => if ok then #[none,handle_ 1,handle_ 2] else #[item_ 0,none,none]
  | .call .retain => #[handle_ 0,handle_ 1]
  | .call .release => #[none]
  | .call (.lock _) => if ok then #[none,guard_ xs,item_ 3] else #[handle_ 0,none,none]
  | .call .unlock => #[none,none,handle_ 3]
  | .call .close => if ok then #[none,item_ 1] else #[handle_ 0,none]

theorem visible_eq (s : Scenario) :
    visible view (x.values.out s.role s.decision) s.role = Typed.slots (sample view x pol m) s.role s.decision.ok := by
  cases s <;> rfl

theorem status (s : Scenario) : (x.values.out s.role s.decision).status = .ofBool s.decision.ok := by cases s <;> rfl

end Vive.C.Sync.Carried
