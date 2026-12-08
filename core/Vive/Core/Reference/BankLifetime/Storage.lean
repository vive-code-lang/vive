-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Frames
import Vive.Core.Reference.BankLifetime.Initial
import Vive.Core.Reference.FrameOccupancy.Octets

namespace Vive.Core.Reference.BankLifetime
variable {ss : Slots}

private theorem erased (xs : List Nat) : Retains ss (moveArgs ss xs) := by
  intro i
  rw [Ownership.move_at]
  split <;> first | exact .same _ | simp [Grows]

private theorem returned (ran : returnOctets ss m i root edit = .ok (value,mem)) : Grows ss[root]! (some value) := by
  obtain ⟨_,_,_,_,⟨read,_⟩ | ⟨_,_,_,_,_,rfl⟩⟩ := ElementLoan.returned ran
  · rw [FrameOccupancy.Composition.source_slot read]; exact .same _
  · simp [Grows]

def structural : Op → Bool
  | .pack .. | .inject .. | .compactOpen .. | .compactClose .. | .compactKeep .. | .compactLast ..
  | .swap .. | .reverseRange .. | .copyWithin .. | .extendWithin .. | .copyFromSlice .. | .appendSlice ..
  | .borrowCell .. | .returnOctets .. | .init .. | .put .. | .releaseEmpty .. | .sinit .. | .sput .. | .smove .. => true
  | _ => false

private theorem one (h : nonOwner v) : Retains ss (ss.set! i v) := by
  apply Retains.set
  intro id ys held
  cases held
  contradiction

private theorem two (left : nonOwner v) (right : nonOwner u) : Retains ss ((ss.set! i v).set! j u) :=
  (one left).trans (one right)

theorem structure_retains (known : structural op) (raw : runOp policy ss m op = .ok out) : Retains ss out.slots := by
  cases op <;> try contradiction
  case pack | inject =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    exact (erased _).trans (.set (by simp [Grows]))
  case returnOctets =>
    obtain ⟨⟨_,_⟩,effect,done⟩ := Result.bind_ok raw
    cases done
    exact .set (returned effect)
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
