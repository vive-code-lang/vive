-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Frames

namespace Vive.Core.Reference.BankLifetime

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
