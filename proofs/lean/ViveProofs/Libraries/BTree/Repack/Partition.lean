-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Size

namespace ViveProofs.Libraries.BTree.Repack

/-! Child intervals are separated by single keys. The first
    remainder children receive one additional entry each. -/
namespace Size

variable (x : Size a (h+1) n)

abbrev width (_ : Size a (h+1) n) := children a (h+1) n
def keys := x.width-1
def total := n-x.keys
def base := x.total / x.width
def extra := x.total % x.width
def len (i : Nat) := x.base + if i < x.extra then 1 else 0
def offset (i : Nat) := i*(x.base+1) + min i x.extra
def budget (i : Nat) := 5*(x.offset i - 5*i)

theorem positive : 2 ≤ x.width := x.fanout.two
theorem digits : x.width ≤ 10 := x.fanout.high
theorem remainder : x.extra < x.width := Nat.mod_lt _ (by have := x.positive; omega)
theorem enough : x.width * 5^(h+1) ≤ n+1 := x.fanout.enough
theorem room : n+1 ≤ x.width * 10^(h+1) := x.fanout.room

theorem covers : x.width*(x.base+1) + x.extra = n+1 := by
  have pos := x.positive
  have low : 1 ≤ 5^(h+1) := Nat.pow_pos (by decide)
  have span := Nat.le_trans (Nat.mul_le_mul_left x.width low) x.enough
  have total_ : x.total+x.width=n+1 := by unfold total keys; omega
  have div : x.width*x.base+x.extra=x.total := by
    unfold base extra; exact Nat.div_add_mod ..
  rw [Nat.mul_add]
  omega

theorem lower : 5^(h+1) ≤ x.base+1 := by
  by_cases tooSmall : x.base+1 < 5^(h+1)
  · have limit := Nat.le_trans (Nat.mul_le_mul_left x.width tooSmall) x.enough
    rw [Nat.mul_succ] at limit
    have := x.remainder
    have := x.covers
    omega
  omega

theorem upper (i : Nat) : x.len i < 10^(h+1) := by
  have full := x.covers
  have hi := x.room
  have pos := x.positive
  have limit : x.base+1 ≤ 10^(h+1) := by
    by_cases small : 10^(h+1) < x.base+1
    · have := Nat.mul_le_mul_left x.width small
      rw [Nat.mul_succ] at this
      omega
    omega
  unfold len
  split
  · by_cases eq : x.base+1 = 10^(h+1)
    · rw [eq] at full
      omega
    omega
  · omega

theorem enoughBase : 4 ≤ x.base := by
  have small : 5^1 ≤ 5^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have := x.lower
  omega

theorem child (i : Nat) (nonroot : c ≠ 20) : Size c h (x.len i) := by
  refine ⟨?_,x.upper i⟩
  rw [if_neg nonroot]
  have := x.lower
  unfold len
  omega

theorem last : x.len x.keys = x.base := by
  have lt : ¬x.keys < x.extra := by have := x.remainder; unfold keys; omega
  simp [len,lt]

theorem end_ : x.offset x.width = n+1 := by
  simpa [offset,Nat.min_eq_right (Nat.le_of_lt x.remainder)] using x.covers

theorem step (i : Nat) : x.offset (i+1) = x.offset i + x.len i + 1 := by
  unfold offset len
  rw [Nat.succ_mul]
  split <;> omega

theorem ordered (lt : i < j) : x.offset i < x.offset j := by
  have h : (i+1)*(x.base+1) ≤ j*(x.base+1) := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at h
  unfold offset
  omega

theorem spent (i : Nat) : 5*i ≤ x.offset i := by
  have low : 5 ≤ x.base+1 := by have := x.enoughBase; omega
  have := Nat.mul_le_mul_left i low
  unfold offset
  omega

theorem nextBudget (i : Nat) : x.budget (i+1) = x.budget i+5*(x.len i-4) := by
  have := x.spent i
  have := x.enoughBase
  unfold budget
  rw [x.step]
  unfold len
  omega

/-- Each reserved child costs twenty words. Its own four keys
    pay for that region, leaving five words per additional key. -/
theorem capacity : 20*x.width+x.budget x.width ≤ 5*credit a n := by
  have := x.spent x.width
  have w : minimum a ≤ x.width := x.fanout.low
  unfold budget
  rw [x.end_] at this ⊢
  unfold credit
  unfold minimum at w
  by_cases root : a=20
  · rw [if_pos root] at w ⊢
    omega
  rw [if_neg root] at w ⊢
  omega

end Size

end ViveProofs.Libraries.BTree.Repack
