-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Request

/-! Relate the constructor and collector loops to their
    logical arrays. Each put appends its original job,
    each take clears its index, and both final drops
    retire exactly one array’s capacity. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Repeated (batch batch_size batch_item)
variable (x : Request)

theorem batch_push (f : Nat → α) : (batch n f).push (f n) = batch (n+1) f := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_push,batch_size]
  by_cases eq : i = n
  · subst i
    rw [if_pos rfl,batch_item _ (by omega)]
  rw [if_neg eq]
  by_cases lt : i < n
  · rw [batch_item _ lt,batch_item _ (by omega)]
  rw [Array.getElem?_eq_none (by rw [batch_size]; omega),Array.getElem?_eq_none (by rw [batch_size]; omega)]

theorem Request.pushed : (x.tasks i).push (x.job i) = x.tasks (i+1) := batch_push _

@[simp] theorem Request.tasks_size : (x.tasks i).size = i := batch_size _
@[simp] theorem Request.rows_size : (x.rows i).size = x.size := batch_size _

theorem Request.current (fit : i < x.size) : (x.rows i)[i]? = some (some (x.result i)) := by
  rw [rows,batch_item _ fit,if_neg (by omega)]

theorem Request.cleared : (x.rows i).set! i none = x.rows (i+1) := by
  apply Array.ext_getElem?
  intro k
  by_cases fit : k < x.size
  · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
    unfold rows
    simp only [batch_item _ fit,batch_size]
    split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
  rw [Array.getElem?_eq_none (by simp; omega),Array.getElem?_eq_none (by simp; omega)]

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
