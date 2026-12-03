-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Request

/-! Identify the queue and indexed table at the group
    boundary with the arrays used in the construction
    and collection loops. A pop reverses the last put. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Repeated (batch batch_size batch_item)
variable {c : Config} (x : Request c)

@[simp] theorem Request.jobs_count : (x.tasks i).size = i := batch_size _
@[simp] theorem Request.row_count : (x.rows i).size = c.size := batch_size _
@[simp] theorem Request.initial_size : x.initial.size = c.size := batch_size _
theorem Request.pushed : (x.tasks i).push (x.job i) = x.tasks (i+1) := Repeated.batch_push _
theorem Request.back (h : i ≠ 0) : (x.tasks i).back? = some (x.job (i-1)) := by
  cases i with | zero => contradiction | succ i => rw [←x.pushed]; simp
theorem Request.pop (h : i ≠ 0) : (x.tasks i).pop = x.tasks (i-1) := by
  cases i with | zero => contradiction | succ i => rw [←x.pushed]; simp
@[simp] theorem Request.empty : x.tasks 0 = #[] := by simp [tasks,batch]
theorem Request.current (fit : i < c.size) : (x.rows i)[i]? = some (some (x.entry i)) := by
  rw [rows,batch_item _ fit,if_neg (by omega)]

theorem Request.clear : (x.rows i).set! i none = x.rows (i+1) := Repeated.cleared _

theorem Request.prefix (fit : n ≤ c.size) : (x.initial.extract 0 n).map Preserving.job = x.tasks n := by
  apply Array.ext_getElem?
  intro i
  by_cases lt : i < n
  · rw [Array.getElem?_map,Array.getElem?_extract]
    simp only [Nat.zero_add,Request.initial_size,Nat.sub_zero,Nat.min_eq_left fit,if_pos lt]
    rw [Request.initial,Request.tasks,batch_item _ (by omega),batch_item _ lt]
    rfl
  rw [Array.getElem?_eq_none (by simp; omega),Array.getElem?_eq_none (by simp; omega)]

theorem Request.shape : x.group.jobs = x.initial.map Preserving.job := by
  have h := x.prefix (n := c.size) (Nat.le_refl _)
  rw [show x.initial.extract 0 c.size = x.initial by rw [←x.initial_size]; simp] at h
  exact h.symm

theorem Request.payloads : Preserving.cells (Preserving.mask c.bad x.initial n) = x.rows n := by
  apply Array.ext_getElem?
  intro i
  by_cases fit : i < c.size
  · rw [Preserving.cells,Preserving.mask,x.initial_size,Array.getElem?_map,batch_item _ fit,Request.rows,batch_item _ fit]
    have val : x.initial[i]! = x.val i := by
      rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Request.initial,batch_item _ fit]; rfl
    rw [val]
    split <;> rfl
  rw [Array.getElem?_eq_none (by simp [Preserving.cells,Preserving.mask]; omega),Array.getElem?_eq_none (by simp; omega)]

theorem Request.arrays (fit : k ≤ c.size) :
    Preserving.split x.group c.bad x.initial k = x.group.finish (x.buffer k) (some (x.table k)) := by
  simp only [Preserving.split,Preserving.rest,Preserving.taken,x.prefix fit,x.payloads,x.initial_size]
  rfl

end Vive.Core.Reference.Library.TaskGroup.Aggregate
