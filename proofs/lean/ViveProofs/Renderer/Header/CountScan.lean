-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitCount.Scan

/-! The portable count loop keeps the original word width. On every
    iteration it discards a zero and shifts one bit into the test position. -/
namespace ViveProofs.Renderer.Header.CountScan
open Vive BitCount

private theorem leading_double {n : Nat} (pos : n ≠ 0) : leading (w+1) (2*n) = leading w n := by
  induction w with
  | zero => simp [leading]; omega
  | succ w ih =>
    change (if 2*n < 2^(w+1) then 1 + leading (w+1) (2*n) else 0) =
      (if n < 2^w then 1 + leading w n else 0)
    have eq : 2*n < 2^(w+1) ↔ n < 2^w := by rw [Nat.pow_succ]; omega
    simp only [eq,ih]

private theorem trailing_extend {n : Nat} (pos : n ≠ 0) (bound : n < 2^w) :
    trailing (w+1) n = trailing w n := by
  induction w generalizing n with
  | zero => omega
  | succ w ih =>
    change (if n%2 = 0 then 1 + trailing (w+1) (n/2) else 0) =
      (if n%2 = 0 then 1 + trailing w (n/2) else 0)
    by_cases h : n%2 = 0
    · rw [Nat.pow_succ] at bound
      rw [if_pos h,if_pos h,ih (by omega) (by omega)]
    · simp only [if_neg h]

theorem leading32 {n : Nat} (bound : n < 2^32) : 32 + leading 32 n = leading 64 n := by
  by_cases h : n = 0
  · simp [h]
  have lo := leading_pos h bound
  have hi := leading_pos (w := 64) h (by omega)
  omega

theorem top {n : Nat} (bound : n < 2^64) : (n &&& 2^63) = 0 ↔ n < 2^63 := by
  have hi : (n &&& 2^63) / 2^63 = (n/2^63) % 2 := by
    rw [Nat.and_div_two_pow]
    simp
  have lo : (n &&& 2^63) % 2^63 = 0 := by rw [Nat.and_mod_two_pow,Nat.mod_self,Nat.and_zero]
  omega

def test (side : BitEnd) (n : Nat) := match side with
  | .high => decide (n < 2^63)
  | .low => n % 2 == 0

def next (side : BitEnd) (n : Nat) := match side with
  | .high => 2*n
  | .low => n/2

theorem step (pos : n ≠ 0) (bound : n < 2^64) (test_ : test side n) :
    next side n ≠ 0 ∧ next side n < 2^64 ∧ scan side 64 n = 1 + scan side 64 (next side n) := by
  cases side with
  | high =>
    have lower : n < 2^63 := by simpa [test] using test_
    simp only [next,scan]
    refine ⟨by omega,by omega,?_⟩
    rw [leading_double (w := 63) pos]
    exact if_pos lower
  | low =>
    have bit : n % 2 = 0 := by simpa [test] using test_
    simp only [next,scan]
    refine ⟨by omega,by omega,?_⟩
    rw [trailing_extend (w := 63) (n := n/2) (by omega) (by omega)]
    exact if_pos bit

theorem stop (end_ : test side n = false) : scan side 64 n = 0 := by
  cases side with
  | high =>
    have lower : ¬n < 2^63 := by simpa [test] using end_
    exact if_neg lower
  | low =>
    have bit : n % 2 ≠ 0 := by simpa [test] using end_
    exact if_neg bit

theorem positive (pos : n ≠ 0) (bound : n < 2^64) : scan side 64 n < 64 := by
  cases side with
  | high => have := leading_pos pos bound; change leading 64 n < 64; omega
  | low => exact trailing_pos pos bound

end ViveProofs.Renderer.Header.CountScan
