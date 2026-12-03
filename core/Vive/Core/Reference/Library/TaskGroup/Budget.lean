-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Storage

/-! Account for a client that allocates an input buffer,
    invokes a group, then retires both the input and any
    returned array. A prior signal takes the short path
    without a private arena. -/
namespace Vive.Core.Reference.Library.TaskGroup.Budget

open Scheduled.Public (Report charged)
variable {l : Group.Linked source p q} {m : Memory}

def release (n : Nat) (m : Memory) := {m with held := m.held-n}
def result (n : Nat) (flag : Bool) (m : Memory) :=
  {m with
    attempts := m.attempts + if n = 0 then 0 else if flag then 2 else 3
    nextArena := m.nextArena + if n = 0 ∨ flag then 0 else 1}

def Refused (limit : Nat) (start m : Memory) := ∃ k, k ≤ limit ∧ m = {start with attempts := start.attempts+k}
def Delivered (n : Nat) (workers : UInt64) (flag : Bool) (start m : Memory) :=
  workers ≠ 0 ∧ {m with arenas := start.arenas} = result n flag start ∧
    (start.arenas[start.nextArena]? = none → ∀ i : Nat, m.arenas[i]? = start.arenas[i]?)

theorem unavailable : Refused limit m m := ⟨0,Nat.zero_le _,rfl⟩

theorem requested : (Reference.request policy m n).2 = {m with
      attempts := m.attempts + if n = 0 then 0 else 1
      held := m.held + if (Reference.request policy m n).1 then n else 0} := by
  unfold Reference.request
  by_cases h : n = 0
  · simp [h]
  simp [h]; split <;> rfl

theorem denied (bound : 0 < limit) (bad : (Reference.request policy m n).1 = false) :
    Refused limit m (Reference.request policy m n).2 := by
  rw [requested,bad]
  refine ⟨if n = 0 then 0 else 1,by split <;> omega,rfl⟩

theorem declined (ok : (Reference.request policy m n).1 = true)
    (charge : Refused 2 (Reference.request policy m n).2 r) : Refused 3 m (release n r) := by
  obtain ⟨i,fit,rfl⟩ := charge
  rw [requested,ok]
  refine ⟨(if n = 0 then 0 else 1)+i,by split <;> omega,?_⟩
  simp [release,Nat.add_assoc]

private theorem enabled (h : Report l y base clones flag (.returned true out_) m after) : y.workers ≠ 0 := by
  generalize eq : Machine.Stop.returned true out_ = stop at h
  cases h with
  | direct on _ => exact on
  | complete on _ _ _ _ => exact on.1
  | disabled _ | decline _ | denied _ _ _ => cases eq

private theorem disposed {x : Group.Input} (ok : (Reference.request policy m n).1 = true)
    (mem : x.memory = (Reference.request policy m n).2) (count : x.jobs.size = n) :
    release n (release n (charged x flag)) = result n flag m := by
  simp only [charged,release,result,count,mem]
  rw [requested,ok]
  by_cases h : n = 0
  · simp [h]
  cases flag <;> simp [h,Nat.add_assoc] <;> omega

theorem delivered (ok : (Reference.request policy m n).1 = true)
    (h : Report l x base clones flag (.returned true slots_) r after)
    (mem : x.memory = (Reference.request policy m n).2) (count : x.jobs.size = n) :
    Delivered n x.workers flag m (release n (release n r)) := by
  have arenas : x.memory.arenas = m.arenas := by rw [mem,requested]
  have pool : x.pool = m.nextArena := by rw [Group.Input.pool_eq,mem,requested]
  refine ⟨enabled h,?_,?_⟩
  · rw [←disposed ok mem count,←h.storage,arenas]; rfl
  · intro fresh i
    have avail : x.memory.arenas[x.pool]? = none := by rw [arenas,pool,fresh]
    exact (h.arenas avail i).trans (congrArg (fun a => a[i]?) arenas)

end Vive.Core.Reference.Library.TaskGroup.Budget
