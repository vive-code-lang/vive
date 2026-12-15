-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Operations

/-! Slice repetition doubles its nonempty prefix until the next copy
    would reach the requested length. The final copy takes exactly
    the remaining number of elements. -/
namespace Vive.Core.Reference.Library.BufferRepeat

def copied (n k : Nat) := min (n-k) k
def grown (n k : Nat) := k + copied n k

theorem growth (within : k ≤ n) : grown n k = min n (k+k) := by unfold grown copied; omega

theorem advance (positive : 0 < k) (small : k < n) : k < grown n k ∧ grown n k ≤ n := by
  unfold grown copied
  omega

def rounds (n k : Nat) := if enough : 0 < k ∧ k < n then rounds n (grown n k) + 1 else 0
termination_by n-k
decreasing_by have := advance enough.1 enough.2; omega

theorem rounds_le (positive : 0 < k) : rounds n k ≤ d ↔ n ≤ k*2^d := by
  induction d generalizing k with
  | zero => rw [rounds]; split <;> simp_all <;> omega
  | succ d ih =>
    rw [rounds]
    split
    · rename_i ready
      have qty := advance ready.1 ready.2
      rw [Nat.succ_le_succ_iff,ih (by omega),growth (by omega)]
      have equal : (k+k)*2^d = k*2^(d+1) := by rw [Nat.add_mul,Nat.pow_succ,←Nat.mul_assoc]; omega
      rw [←equal]
      by_cases last : n ≤ k+k
      · rw [Nat.min_eq_left last]
        have prior : n ≤ n*2^d := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        exact ⟨fun _ => Nat.le_trans prior (Nat.mul_le_mul_right _ last),fun _ => prior⟩
      · rw [Nat.min_eq_right (by omega)]
    · have low : k ≤ k*2^(d+1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      omega

theorem rounds_bound (n : UInt64) : rounds n.toNat 1 ≤ 64 := by
  rw [rounds_le (by decide),Nat.one_mul]
  exact Nat.le_of_lt n.toNat_lt

def room (n : UInt64) (k : Nat) := n-k.toUInt64
def width (n : UInt64) (k : Nat) := if room n k < k.toUInt64 then room n k else k.toUInt64

theorem cast {n : UInt64} (le : k ≤ n.toNat) : k.toUInt64.toNat = k :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt le n.toNat_lt)

theorem room_eq {n : UInt64} (le : k ≤ n.toNat) : (room n k).toNat = n.toNat-k := by
  have prior : k.toUInt64 ≤ n := UInt64.le_iff_toNat_le.mpr (by rwa [cast le])
  rw [room,UInt64.toNat_sub_of_le _ _ prior,cast le]

theorem width_eq {n : UInt64} (le : k ≤ n.toNat) : (width n k).toNat = copied n.toNat k := by
  simp only [width,UInt64.lt_iff_toNat_lt,cast le,room_eq le,copied]
  split <;> first | rw [room_eq le]; omega | rw [cast le]; omega

end Vive.Core.Reference.Library.BufferRepeat
