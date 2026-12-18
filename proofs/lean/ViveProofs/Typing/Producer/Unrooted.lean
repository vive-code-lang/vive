-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.PlainGroups
import ViveProofs.Typing.Producer.Entry

/-! The absence of named origins is shared by the issued declaration
    and the body scope. Local reference chains can still retire. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

theorem Unrooted.atSlot (h : Unrooted d) (i : Nat) : d.slots[i]!.origins = none := by
  by_cases ix : i < d.slots.length
  · rw [getElem!_pos _ i ix]
    exact h _ (List.getElem_mem _)
  rw [getElem!_neg _ i ix]
  rfl

theorem Unrooted.slot (h : Unrooted d) (i : Nat) : ((env p d plan).slot i).origins = none := by
  rw [slot_eq,h.atSlot]

theorem Unrooted.locals (h : Unrooted d) : Plain.Unbound (env p d plan) := by
  intro i; simp [Env.roots,origins,h.slot]

theorem Unrooted.scope (h : Unrooted q.decl) (made : Issued q c t) : Unrooted c.scope.decl := by
  intro s mem
  have m : Admission.home s ∈ Admission.layout c.scope.decl := List.mem_map.mpr ⟨s,mem,rfl⟩
  rw [←made.layout] at m
  obtain ⟨v,member,eq⟩ := List.mem_map.mp m
  simpa [h _ member] using congrArg Slot.origins eq.symm

theorem Unrooted.source (h : Unrooted q.decl) (made : Issued q c t) : Check.Flow.Plain.Unbound c.scope := by
  intro i
  rw [scope_slot made.recorded.trace.configured,(h.scope made).atSlot]

end ViveProofs.Typing.Producer
