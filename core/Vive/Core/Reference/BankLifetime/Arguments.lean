-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Frames
import Vive.Core.Reference.Preparation

namespace Vive.Core.Reference.BankLifetime

variable {i j k : Nat} {ids : List Nat} {ss : Slots}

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
