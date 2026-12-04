-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Operations

/-! A nonempty initialized prefix doubles until its next copy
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

theorem replicates (x : α) (upper : k ≤ n) :
    IndexedBuffer.extendWithin (Array.replicate k x) n 0 (copied n k) = some (Array.replicate (grown n k) x) := by
  have fit : 0 ≤ copied n k ∧ copied n k ≤ (Array.replicate k x).size ∧ (Array.replicate k x).size+(copied n k-0) ≤ n := by
    simp only [copied,Array.size_replicate]
    omega
  rw [IndexedBuffer.extendWithin,if_pos fit]
  congr 1
  apply Array.ext
  · simp [grown,copied]
  intro i _ _
  simp [Array.getElem_append]

end Vive.Core.Reference.Library.BufferRepeat
