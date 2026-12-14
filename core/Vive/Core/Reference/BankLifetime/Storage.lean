-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Rules
import Vive.Core.Reference.BankLifetime.Frames
import Vive.Core.Reference.BankLifetime.Initial
import Vive.Core.Reference.ObjectCodec.Image
import Vive.Core.Reference.ElementLoan

namespace Vive.Core.Reference.BankLifetime
variable {ss : Slots}

private theorem erased (xs : List Nat) : Retains ss (moveArgs ss xs) := by
  intro i
  rw [moveArgs_value]
  split <;> first | exact .same _ | simp [Grows]

private theorem one (h : nonOwner v) : Retains ss (ss.set! i v) := by
  apply Retains.set
  intro id ys held
  cases held
  contradiction

private theorem two (left : nonOwner v) (right : nonOwner u) : Retains ss ((ss.set! i v).set! j u) :=
  (one left).trans (one right)

private theorem decoded (h : readObject shape bytes offset = some x) : nonOwner (some x) := by
  cases shape
  · rw [ObjectCodec.read_scalar] at h
    obtain ⟨_,k,_⟩ := ObjectCodec.canonical h
    cases k.carrier <;> rfl
  all_goals
    rw [ObjectCodec.decode_parts (by rfl),Option.map_eq_some'] at h
    obtain ⟨_,_,rfl⟩ := h
    rfl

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
  exact one ok

theorem structure_retains (known : structural op) (raw : runOp policy ss m op = .ok out) : Retains ss out.slots := by
  cases op <;> try contradiction
  case pack | inject =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    exact (erased _).trans (.set (by simp [Grows]))
  case restore => exact returned raw
  all_goals
    apply (show Result.Ensures (fun e : Effect => Retains ss e.slots) _ → _ from by
      intro h; unfold Result.Ensures at h; exact h _ raw)
    simp only [runOp]
    repeat' first
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact .same _
      | exact one rfl
      | exact two rfl rfl
      | intro _
      | split

end Vive.Core.Reference.BankLifetime
