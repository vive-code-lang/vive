-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Inventory

/-! The group owns the quota for its result slots and one
    temporary descriptor. Creating and retiring this storage
    preserve the owner and destructor inventory. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Ownership (Asset Balance)
variable {x : Input}

structure Charge (m n : Memory) (k : Nat) : Prop where
  owners : n.owners = m.owners
  released : n.released = m.released
  host : n.hostReleased = m.hostReleased
  units : n.held = m.held + k

theorem requested (ok : (Reference.request p m k).1) : Charge m (Reference.request p m k).2 k := by
  unfold Reference.request at *
  by_cases empty : k = 0
  · subst k; exact ⟨rfl,rfl,rfl,rfl⟩
  simp only [beq_iff_eq,if_neg empty] at *
  exact ⟨rfl,rfl,rfl,by rw [if_pos ok]⟩

theorem Charge.balance (s : Charge m n k) (added : ∀ a, g a = f a + a.quota k) : Balance f m g n := by
  refine ⟨by simp [s.owners],fun a => ?_⟩
  rw [added]
  cases a <;> simp [Asset.released,Asset.held,Asset.quota,s.owners,s.host,s.released,s.units,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem outputCost (a : Asset) : a.frame (x.finish v out) = a.value v + a.slot out := by
  simp [Asset.frame,Input.finish,Cancellation.packed]
theorem inputCost (a : Asset) : a.frame x.args = a.value x.buffer := by simp [Input.args,outputCost]

private theorem noPayload (a : Asset) : a.frame (Array.replicate k none) = 0 := by
  unfold Asset.frame
  apply weight.zero
  intro x h
  have same : x = none := (List.mem_replicate.mp (show x ∈ List.replicate k none by simpa using h)).2
  simp [same]

theorem directBalance (ok : x.direct.1) :
    Balance (fun a => a.frame x.args) x.memory (fun a => a.frame x.short) x.direct.2 := by
  refine (requested ok).balance fun a => ?_
  simp [Input.short,ok,outputCost,inputCost,Input.bare,noPayload]

private theorem charged (ok : x.allocate.1) : Charge x.memory x.pending (x.jobs.size+1) := by
  have h : Charge x.provided x.allocate.2 x.jobs.size := requested ok
  refine ⟨h.owners,h.released,h.host,?_⟩
  have n := h.units
  change x.allocate.2.held = x.memory.held + 1 + x.jobs.size at n
  change x.allocate.2.held = _
  omega

theorem initialBalance (ok : x.allocate.1) :
    Balance (fun a => a.frame x.args) x.memory (inventory x.prepared) x.pending := by
  refine (charged ok).balance fun a => ?_
  have old : x.prepared.original = x.buffer := rfl
  simp only [inventory,old,inputCost,published,Asset.indexed,results,Destination.finish,x.initial,
    Array.map_replicate,Array.size_replicate,noPayload,Nat.add_zero]
  cases a <;> simp [Asset.quota,Nat.add_assoc]

theorem returnedBalance (funds : inventory t .capacity ≤ t.memory.held) :
    Balance (inventory t) t.memory (fun a => a.frame (x.finish t.original (some (published t))))
      (SharedCell.dispose (retire t)) := by
  have held : 1 ≤ t.memory.held := by simp [inventory,Asset.quota] at funds; omega
  refine ⟨Nat.le_refl _,fun a => ?_⟩
  simp only [outputCost,Asset.some,inventory]
  cases a <;> simp [Asset.quota,Asset.released,Asset.held,SharedCell.dispose,retire]
  omega

end Vive.Core.Reference.Library.TaskGroup.Group
