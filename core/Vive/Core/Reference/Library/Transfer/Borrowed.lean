-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Destruction.Unwind
import Vive.Core.Reference.Library.Adapter.Payload
import Vive.Core.Reference.Provider.Synchronous.Origin
import Vive.Core.ReferenceFacts

/-! A frame containing only borrowed objects and scalar
    values has no destruction effect. This remains true
    as the caller relinquishes the callback receiver. -/
namespace Vive.Core.Reference.Library.Transfer

open Adapter (Env Payload Fields Structured)
open Provider.Synchronous (retained disposed)

def Free (v : Value) := ∀ m, release v m = m
def Borrowed (slots : Slots) := ∀ (i : Nat) v, slots[i]? = some (some v) → Free v

mutual
private theorem free (e : Env W V) (h : ∀ v, Free (e.object v)) (p : Payload W V) : Free (p.value e) := by
  intro m
  cases p with
  | atom v => exact h v m
  | word _ | ref _ => simp [release,Payload.value]
  | record fs => simp only [Payload.value,release,freeFields e h fs]

private theorem freeFields (e : Env W V) (h : ∀ v, Free (e.object v)) (fs : Fields W V) (m : Memory) :
    (fs.values e).foldr release m = m := by
  cases fs with
  | nil => rfl
  | cons x xs => rw [Fields.values,List.foldr_cons,freeFields e h xs,free e h x]
end

theorem borrowed (e : Env W V) (s : Structured W V) (h : ∀ v, Free (e.object v)) (saved : Borrowed e.saved) :
    Borrowed (e.structured.slots s) := by
  intro i v hit
  rw [Env.slots,Array.getElem?_map] at hit
  obtain ⟨sym,_,eq⟩ := Option.map_eq_some.mp hit
  cases sym with
  | vacant => contradiction
  | word _ => cases eq; intro m; simp [release]
  | object x => cases eq; exact free e h x
  | saved j =>
    change e.saved[j]! = some v at eq
    rw [CallInventory.value_eq_join] at eq
    apply saved j v
    cases val : e.saved[j]? <;> simp_all

theorem Borrowed.rest {s : Slots} (c : Borrowed s) : Borrowed (s.set! i none) := by
  intro j v hit
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hit
  split at hit
  · split at hit <;> cases hit
  · exact c _ _ hit

private theorem retire (xs : List Value) (h : ∀ v ∈ xs, Free v) (m : Memory) :
    xs.foldl (fun st v => release v st) m = m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,h x (by simp)]
    exact ih (fun v hv => h v (.tail _ hv))

theorem retireOrdered (f : Machine.Frame) (h : ∀ v, some v ∈ f.slots.toList → Free v) (m : Memory) :
    releaseSlots f.unwinding.slots m = m := by
  change Machine.unwindStack [] (releaseSlots f.unwinding.slots m) = m
  rw [Destruction.unwind_active]
  apply retire
  intro v hit
  simp only [Destruction.unwindValues,List.map_nil,List.flatMap_singleton,List.mem_reverse] at hit
  obtain ⟨slot,mem,eq⟩ := List.mem_filterMap.mp hit
  change slot = some v at eq
  rw [eq] at mem
  exact h v ((Cleanup.orderedSlots_perm _ _).mem_iff.mp mem)

theorem Borrowed.disposed {r : Provider.Replay.Request p f} (s : Borrowed f.slots) : disposed r [] m = m := by
  have rest_ : Borrowed (retained r).slots := by
    unfold retained
    split
    · exact s
    · exact s.rest
  change releaseSlots (retained r).unwinding.slots m = m
  apply retireOrdered
  intro v mem
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at found
  exact rest_ _ _ found

end Vive.Core.Reference.Library.Transfer
