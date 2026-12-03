-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Request

/-! Relate the constructor and collector loops to their
    logical arrays. Each put appends its original job,
    each take clears its index, and both final drops
    retire exactly one array’s capacity. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Repeated (batch batch_size batch_item)
variable (x : Request)

theorem batch_push (f : Nat → α) : (batch n f).push (f n) = batch (n+1) f := Repeated.batch_push _

theorem Request.pushed : (x.tasks i).push (x.job i) = x.tasks (i+1) := batch_push _

@[simp] theorem Request.tasks_size : (x.tasks i).size = i := batch_size _
@[simp] theorem Request.rows_size : (x.rows i).size = x.size := batch_size _

theorem Request.current (fit : i < x.size) : (x.rows i)[i]? = some (some (x.result i)) := by
  rw [rows,batch_item _ fit,if_neg (by omega)]

theorem Request.cleared : (x.rows i).set! i none = x.rows (i+1) := Repeated.cleared _

theorem Request.done_ : x.rows x.size = Array.replicate x.size none := by
  apply Array.ext_getElem?
  intro i
  by_cases fit : i < x.size
  · rw [Request.rows,batch_item _ fit,if_pos fit]; simp [fit]
  · rw [Array.getElem?_eq_none (by simp; omega),Array.getElem?_eq_none (by simp; omega)]

theorem Request.inert : Reference.release (x.job i) m = m := by
  simp [job,Repeated.items,Repeated.job,Reference.release]

theorem Request.dropJobs : Reference.release (x.buffer i) m = x.release m := by
  unfold buffer
  rw [Reference.release]
  induction i with
  | zero => simp [Request.tasks,batch,Request.release]
  | succ i ih => rw [←x.pushed,Array.foldr_push,x.inert]; exact ih

private theorem discard {cells : Slots} (empty : cells = Array.replicate n none) :
    Reference.release (.indexed size_ cells) m = {m with held := m.held-n} := by
  subst cells
  rw [Reference.release,← Array.foldr_toList,Array.size_replicate,Array.toList_replicate]
  generalize {m with held := m.held-n} = mem
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

theorem Request.dropResults : Reference.release (x.table x.size) m = x.release m := discard x.done_

end Vive.Core.Reference.Library.TaskGroup.Checksum
