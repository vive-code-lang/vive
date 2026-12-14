-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Rules
import Vive.Core.Reference.BankLifetime.Frames
import Vive.Core.Reference.BankLifetime.Initial
import Vive.Core.Reference.ObjectCodec.Decode
import Vive.Core.Reference.ElementLoan

namespace Vive.Core.Reference.BankLifetime
variable {ss : Slots}

theorem Retains.erased (xs : List Nat) : Retains ss (moveArgs ss xs) := by
  intro i
  rw [moveArgs_value]
  split <;> first | exact .same _ | simp [Grows]

theorem Retains.write (h : nonOwner v) : Retains ss (ss.set! i v) := by
  apply Retains.set
  intro id ys held
  cases held
  contradiction

theorem Retains.write_two (left : nonOwner v) (right : nonOwner u) : Retains ss ((ss.set! i v).set! j u) :=
  (Retains.write left).trans (Retains.write right)

private theorem decoded (read : readObject shape bytes offset = some x) : nonOwner (some x) := by
  apply (ObjectCodec.read_form read).raw.values (P := fun y => nonOwner (some y))
  · intro _ _ scalar
    cases scalar <;> rfl
  · exact fun _ _ => rfl

private theorem returned (raw : runOp policy ss m (.restore root i extent elem edit) = .ok out) :
    Retains ss out.slots := by
  obtain ⟨_,closed,_,result⟩ := ElementLoan.restored raw
  cases edit
  · rw [show out.slots = ss from result]; exact .same _
  obtain ⟨_,item,_,read,slots⟩ := result
  rw [slots]
  split at read
  rotate_left
  · rw [read,closed.slots]; exact .same _
  have ok : nonOwner (some item) := by
    cases extent with
    | slice => contradiction
    | buffer _ => obtain ⟨_,_,_,_,_,rfl⟩ := ElementLoan.buffer_restored read; rfl
    | fixed _ _ | place _ => exact decoded read
  exact .write ok

theorem structure_retains (known : structural op) (raw : runOp policy ss m op = .ok out) : Retains ss out.slots := by
  cases op <;> try contradiction
  case pack | inject =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    exact (Retains.erased _).trans (.write rfl)
  case restore => exact returned raw
  all_goals
    simp only [runOp] at raw
    repeat' first
      | obtain ⟨_,_,raw⟩ := Result.bind_ok raw
      | split at raw
      | cases raw <;> (with_reducible first | apply Retains.same | apply Retains.write | apply Retains.write_two) <;> rfl

end Vive.Core.Reference.BankLifetime
