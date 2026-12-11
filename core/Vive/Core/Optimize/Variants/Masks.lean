-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Variants
import Vive.Core.CallFrameProof
import Vive.Core.Reference.Refusal

/-! Tag sets and their interpretation at a physical slot. A borrowed
    case reads the tag inside one reference. -/
namespace Vive.Core.Optimizer.Variants
open Reference

@[simp] theorem arm_at (i j : Nat) : (arm i).testBit j = decide (i = j) := by
  rw [arm,BitMask.bit,Nat.one_shiftLeft,Nat.testBit_two_pow]

@[simp] theorem allTags_at (n i : Nat) : (allTags n).testBit i = decide (i < n) := by
  rw [allTags,BitMask.full,BitMask.bit,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

theorem nonzero {a i : Nat} (h : a.testBit i) : a ≠ 0 := by
  intro eq; simp [eq] at h

theorem hasArm (seen : tags.testBit i) : tags &&& arm i ≠ 0 :=
  nonzero (i := i) (by simp [Nat.testBit_and,seen])

theorem remaining (seen : tags.testBit i) (different : i ≠ j) : (remove tags j).testBit i := by
  simp [remove,BitMask.without,Nat.testBit_xor,Nat.testBit_and,Ne.symm different,seen]

theorem predicted (hit : predict tags i = some ok) (seen : tags.testBit j) : (j == i) = ok := by
  unfold predict at hit
  split at hit
  · rename_i same
    rw [beq_iff_eq.mp same,arm_at,decide_eq_true_eq] at seen
    cases hit; simp [seen]
  split at hit
  · rename_i none_
    cases hit
    have ne : j ≠ i := fun eq => hasArm (eq ▸ seen) (beq_iff_eq.mp none_)
    simp [ne]
  · contradiction

def tag : Value → Option Nat
  | .record (.word t :: _) | .reference (.record (.word t :: _)) => some t.toNat
  | _ => none

def active (s : Slots) (i : Nat) := s[i]?.join.bind tag

def Holds (i tags : Nat) (s : Slots) := ∀ n, active s i = some n → tags.testBit n = true

theorem present (read : liveAt s i = .ok v) : s[i]?.join = some v := by
  unfold liveAt at read
  split at read <;> first | contradiction | (cases read; assumption)

theorem observed (read : variantAt s i b = .ok (n,fields)) : active s i = some n := by
  obtain ⟨v,live,next⟩ := Result.bind_ok read
  simp only [active,present live,Option.some_bind]
  cases b <;> simp [bind,Except.bind,pure,Except.pure] at next
  all_goals repeat' first | contradiction | (cases next; rfl) | split at next

theorem merged (eq : (old ||| new) == old) (h : Holds i new s) : Holds i old s := by
  intro n hit
  rw [←beq_iff_eq.mp eq]
  simp [Nat.testBit_or,h n hit]

end Vive.Core.Optimizer.Variants
