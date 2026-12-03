-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Execute

/-! The aggregate depends on the worker schedule only
    through the group’s success or refusal. For the
    standard nine-job instance, specialize its formula
    to the six public numeric outcomes. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

variable {c : Config} {x y : Request c}

theorem Request.same (a : x.special = y.special) (b : x.prior = y.prior) (tag : Bool) :
    x.answer tag = y.answer tag := by
  have values : x.val = y.val := by funext i; simp only [Request.val,Request.changeAt,a]
  have weights : x.weight = y.weight := by funext i; simp only [Request.weight,values]
  simp only [Request.answer,Request.bias,Request.starting,Request.subtotal,Request.stopped,Request.initial,b,values,weights]

def sync : Config := ⟨9,8,1,0,2,1000,100,0⟩

def count (reject : UInt64) (ran : Bool) : UInt64 :=
  if reject = 1 then if ran then 304 else 1204
  else if reject = 2 then if ran then 394 else 1385
  else if ran then 285 else 1285

private def sample (r : UInt64) : Request sync := ⟨0,r,0,{},{}⟩

theorem Request.sync_value (eq : c = sync) (x : Request c) (ran : Bool) : x.answer ran = count x.reject ran := by
  subst c
  by_cases err : x.reject = 1
  · rw [Request.same (y := sample 1) (by simp [special,sample,err]) (by simp [prior,sample,err]),err]
    cases ran <;> decide
  by_cases early : x.reject = 2
  · rw [Request.same (y := sample 2) (by simp [special,sample,early]) (by simp [prior,sample,early]),early]
    cases ran <;> decide
  rw [Request.same (y := sample 0) (by simp [special,sample,sync,err]) (by simp [prior,sample,sync,early])]
  simp only [count,if_neg err,if_neg early]
  cases ran <;> decide

theorem Answer.value (h : Answer x true slots mem) :
    ∃ ran, slots[2]! = word (x.answer ran) ∧ Budgeted x ran mem := by
  obtain ⟨tag,out,used⟩ := h
  exact ⟨tag,out.read 2 (show 2 < 3 by decide),used⟩

theorem Answer.sync_value (h : Answer x true slots mem) (eq : c = sync) :
    ∃ ran, slots[2]! = word (count x.reject ran) ∧ Budgeted x ran mem := by
  obtain ⟨tag,val,cost⟩ := h.value
  rw [Request.sync_value eq] at val
  exact ⟨tag,val,cost⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
