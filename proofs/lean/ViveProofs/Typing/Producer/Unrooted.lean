-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.PlainGroups
import ViveProofs.Typing.Producer.Entry

/-! Without named origins a declaration supplies no windows
    whose parents need promoting across a local retirement. -/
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
  have raw := h.scope made
  constructor
  · intro i; rw [scope_slot made.recorded.trace.configured,raw.atSlot]
  intro i; rw [←Check.indexedSlot]
  simpa [getElem!_def] using raw.atSlot i

theorem Unrooted.retired (h : Unrooted d) : retire (env p d plan) f op = f := by
  have none_ : returnedWindows (env p d plan) = [] := by simp [returnedWindows,h.slot]
  simp [retire,none_]

theorem Unrooted.windows (h : Unrooted q.decl) (made : Issued q c t) : c.returnedWindows = [] := by
  have raw := h.scope made
  obtain ⟨_,d,_,_,_,rfl⟩ := made.recorded.trace.configured
  change Unrooted d at raw
  change Check.Flow.namedWindows d.slots.toArray = []
  rw [Check.Flow.namedWindows_eq]
  apply List.filter_eq_nil_iff.mpr
  intro i _
  have off : d.slots.toArray[i]!.origins = none := by simpa [getElem!_def] using raw.atSlot i
  simp only [off,Option.isSome_none,Bool.and_false,Bool.false_eq_true,not_false_eq_true]

theorem Unrooted.promoted (h : Unrooted q.decl) (made : Issued q c t) :
    Check.Flow.promote c ins row = row := by
  cases ins <;> try rfl
  simp [Check.Flow.promote,Check.Flow.retireWindows,h.windows made,Id.run,pure]

end ViveProofs.Typing.Producer
