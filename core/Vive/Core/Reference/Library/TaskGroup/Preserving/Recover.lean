-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Preserving.Cancellation

/-! Reconstruct the original job array from the two public
    outputs. Each index occurs exactly once, regardless
    of which sibling observed a cancellation first. -/
namespace Vive.Core.Reference.Library.TaskGroup.Preserving

open Repeated (batch batch_item batch_size)
variable {x : Group.Input} {xs : Array UInt64}

def restored (queue : Array Value) (results : Slots) (i : Nat) : Option Value :=
  match queue[i]?,results[i]? with
  | some v,some none => some v
  | none,some (some (.record [.word _,v])) => some v
  | _,_ => none

def recover (slots : Slots) : Option Slots := do
  let some (.buffer _ jobs) := slots[1]! | none
  let some (.indexed _ rows) := slots[3]! | none
  return batch rows.size (restored jobs rows)

theorem reassemble (k : Nat) :
    recover (split x bad xs k) = some ((xs.map job).map some) := by
  let rows := cells (mask bad xs k)
  let old := (xs.extract 0 k).map job
  change some (batch rows.size (restored old rows)) = _
  have n : rows.size = xs.size := by simp [rows,cells,mask]
  rw [n]
  apply congrArg some
  apply Array.ext_getElem?
  intro i
  by_cases fit : i < xs.size
  · rw [batch_item _ fit]
    simp only [restored,old,rows,cells,mask,Array.getElem?_map,batch_item _ fit,
      Array.getElem?_extract,getElem?_pos xs i fit,Option.map_some]
    by_cases kept : i < k
    · simp [kept,fit,show i < min k xs.size by omega]
    · simp [kept,fit,show ¬i < min k xs.size by omega,pack,Lane.outcome,getElem!_pos xs i fit]
  rw [Array.getElem?_eq_none (by simp; omega),Array.getElem?_eq_none (by simp; omega)]

theorem recover_prefix (seen : Prefix (split x bad xs k) returned_) :
    recover returned_ = some ((xs.map job).map some) := by
  unfold recover
  rw [seen.read 1 (show 1<4 by decide),seen.read 3 (show 3<4 by decide)]
  exact reassemble (x := x) (bad := bad) k

end Vive.Core.Reference.Library.TaskGroup.Preserving
