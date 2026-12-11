-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Access

/-! A bank cleanup releases the word and owner slots outside the
    retained inputs. Its producer checks every release for loans. -/
namespace Vive.Core.Check.Flow.Cleanup

open Result
open Typing (cleanSlot applyChanges)

variable {held : Nat → Bool}

def Aligned (d : Proc) (g : Typing.Env) := ∀ slot i, d.slots[i]? = some slot →
  ValueInputs.clears (ValueInputs.retained d i) slot.ty = cleanSlot g i

theorem Aligned.order (align : Aligned d g) :
    ValueInputs.cleanup d = (List.range d.slots.length).filter (cleanSlot g) := by
  have pick (xs : List (Slot × Nat)) (seen : ∀ item ∈ xs, item ∈ d.slots.zipIdx) :
      xs.filterMap (ValueInputs.clearing d) = (xs.map Prod.snd).filter (cleanSlot g) := by
    induction xs with
    | nil => rfl
    | cons item rest ih =>
      have ok := align _ _ (List.mem_zipIdx_iff_getElem?.mp (seen item List.mem_cons_self))
      have tail := ih (fun x hx => seen x (List.mem_cons_of_mem _ hx))
      simp only [List.filterMap_cons, List.map_cons, List.filter_cons, ValueInputs.clearing,
        ValueInputs.BankSlot.clear?, ValueInputs.bankSlot, ok, tail]
      cases cleanSlot g item.2 <;> rfl
  simpa only [ValueInputs.cleanup, List.zipIdx_map_snd, List.range_eq_range'] using pick d.slots.zipIdx (fun _ h => h)

private theorem scanned {step : Nat → Live → Result (ForInStep Live)} {ids : List Nat}
    (ran : forIn ids s step = .ok next)
    (each : ∀ i row act, step i row = .ok act → act = .yield (mark row i false) ∧ held i = false) :
    next = applyChanges s (ids.map (·,SlotState.vacant)) ∧ ∀ i ∈ ids, held i = false := by
  induction ids generalizing s with
  | nil => exact ⟨(Except.ok.inj ran).symm, by simp⟩
  | cons i ids ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨act, first, rest⟩ := bind_ok ran
    obtain ⟨rfl, valid⟩ := each _ _ _ first
    obtain ⟨eq, more⟩ := ih rest
    exact ⟨eq, List.forall_mem_cons.mpr ⟨valid, more⟩⟩

theorem success (align : Aligned c.decl g) (width : s.size = c.decl.slots.length)
    (ran : transfer c pc held s (.bank .cleanup) = .ok (a,b)) :
    (a = Typing.result g s (.bank .cleanup) true ∧ b = s) ∧
    ∀ i ∈ List.range s.size, cleanSlot g i → held i = false := by
  simp only [transfer, bind_pure] at ran
  obtain ⟨out, loop, eq⟩ := bind_ok ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
  rw [align.order, ← width] at loop
  obtain ⟨ok, free⟩ := scanned (held := held) loop (by
    intro i row act hit
    simp only [requireAvailable] at hit
    split at hit
    · contradiction
    exact ⟨(Except.ok.inj hit).symm, Bool.eq_false_iff.mpr (by assumption)⟩)
  exact ⟨⟨ok,rfl⟩, fun i inside clean => free i (List.mem_filter.mpr ⟨inside, clean⟩)⟩

theorem reads (align : Aligned c.decl g) (width : s.size = c.decl.slots.length)
    (ran : transfer c pc (SlotState.hasLoan s) s (.bank .cleanup) = .ok out)
    (sep : Typing.Separates g s (.bank .cleanup)) : Typing.Reads g s (.bank .cleanup) := by
  refine ⟨?_,?_,sep,?_⟩
  · intro _ bad; contradiction
  · intro _ bad; contradiction
  intro i bound target
  exact AccessFacts.Free.available ((success align width ran).2 i bound target)

end Vive.Core.Check.Flow.Cleanup
