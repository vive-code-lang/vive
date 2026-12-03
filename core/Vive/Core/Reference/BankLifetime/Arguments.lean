-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Frames

namespace Vive.Core.Reference.BankLifetime
open System (Row)

/-- The generic slot transfers use the same fallback as Scheduler. -/
scoped instance rowDefault : Inhabited Row := ⟨Row.empty 0⟩

variable {i j k : Nat} {ids : List Nat} {ss : Slots}

theorem once (unique : ids.Nodup) (jSlot : ids[j]? = some i) (kSlot : ids[k]? = some i) : j = k := by
  induction ids generalizing j k with
  | nil => simp at jSlot
  | cons x xs ih =>
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp unique
    cases j <;> cases k
    · rfl
    · cases jSlot; exact (apart (List.mem_of_getElem? kSlot)).elim
    · cases kSlot; exact (apart (List.mem_of_getElem? jSlot)).elim
    · exact congrArg Nat.succ (ih tail jSlot kSlot)

section
variable {α : Type} [Inhabited α] {s t : Array α}

theorem gatherSize : (CallSlots.gather s ids).size = ids.length := by rw [←CallSlots.gather_eq]; simp

theorem collected (actual : ids[j]? = some i) : (CallSlots.gather s ids)[j]? = some s[i]! := by
  rw [←CallSlots.gather_eq]
  simp [actual]

private theorem outside (s t : Array α) (ids : List Nat) (index : Nat) (absent : i ∉ ids) :
    (CallSlots.restore.go t ids index s)[i]? = s[i]? := by
  induction ids generalizing s index with
  | nil => rfl
  | cons j ids ih =>
    have apart : j ≠ i := fun e => absent (by simp [e])
    rw [CallSlots.restore.go,ih _ _ (fun h => absent (.tail _ h))]
    simp [Array.set!_eq_setIfInBounds,apart]

theorem unsent (absent : i ∉ ids) : (CallSlots.restore s ids t)[i]? = s[i]? :=
  outside s t ids 0 absent

private theorem sent (s t : Array α) (ids : List Nat) (index : Nat) (unique : ids.Nodup)
    (map_ : ids[j]? = some i) (inside : i < s.size) :
    (CallSlots.restore.go t ids index s)[i]? = some t[index+j]! := by
  induction ids generalizing j s index with
  | nil => simp at map_
  | cons x xs ih =>
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp unique
    rw [CallSlots.restore.go]
    cases j with
    | zero =>
      cases map_
      rw [outside _ _ _ _ apart]
      simp [Array.set!_eq_setIfInBounds,inside]
    | succ k =>
      have room : i < (s.set! x t[index]!).size := by simpa [Array.set!_eq_setIfInBounds]
      rw [ih _ _ tail (j := k) map_ room,show index+1+k=index+(k+1) by omega]

theorem published (unique : ids.Nodup) (actual : ids[j]? = some i) (room : i < s.size) :
    (CallSlots.restore s ids t)[i]? = some t[j]! := by
  simpa [CallSlots.restore] using sent s t ids 0 unique actual room

theorem restoreSize : (CallSlots.restore s ids t).size = s.size := by
  rw [←CallSlots.restore_eq]
  exact ids.zipIdx.foldlRecOn (motive := fun a : Array α => a.size = s.size) _ rfl fun _ h pair _ => by
    cases pair
    simpa [Array.set!_eq_setIfInBounds] using h

end

def Picked (slots : Slots) (actuals : List Nat) (args : Slots) :=
  ∀ j i : Nat, actuals[j]? = some i → Grows slots[i]! args[j]!

theorem picked (prepared : prepareCall ss ids ws = .ok (some (args,parents))) : Picked ss ids args := by
  intro j i actual token ys held
  have bound := Ownership.inFrame held
  rw [getElem!_pos args j bound] at held
  have got : args[j]? = some (some (.owner token ys)) := by simpa [bound] using held
  obtain ⟨_,index,slot⟩ := prepare_whole_source prepared (by simp) got
  cases Option.some.inj (index.symm.trans actual)
  exact ⟨ys,slot,Nat.le_refl _⟩

theorem parents (ps : List (Nat × ByteView)) (ss : Slots) : Retains ss (restoreParents ps ss) := by
  induction ps generalizing ss with
  | nil => exact .same _
  | cons head tail ih =>
    obtain ⟨i,r⟩ := head
    exact (Retains.set (i := i) (v := some (.byteView r)) (by simp [Grows])).trans (ih _)

end Vive.Core.Reference.BankLifetime
