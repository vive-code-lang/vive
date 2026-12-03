-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Control.Model

/-!
# Relating register masks to the fields they select

The high and low pieces of a bit mask use disjoint ranges.
`parts` decomposes an arbitrary masked word into its low
masked bits and a high masked quotient. Specializing it to
the three architecture masks exposes each rounding, trapping
and subnormal-control field individually.
-/

namespace ViveProofs.Exports.Floating.Control

def field (x n k : Nat) := x / 2^n % 2^k

theorem parts (x k hi lo : Nat) (lt : lo < 2^k) :
    x &&& (2^k*hi + lo) = (x &&& lo) + 2^k * ((x / 2^k) &&& hi) := by
  have shr : (2^k*hi + lo) / 2^k = hi := by
    rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt lt, Nat.add_zero]
  have low : (2^k*hi + lo) % 2^k = lo := by simp [Nat.mod_eq_of_lt lt]
  have mask : (x % 2^k &&& lo) = (x &&& lo) := by
    have sub := Nat.and_mod_two_pow (a := x) (b := lo) (n := k)
    simpa [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (Nat.and_lt_two_pow x lt)] using sub.symm
  rw [← Nat.mod_add_div (x &&& (2^k*hi + lo)) (2^k), Nat.and_mod_two_pow, Nat.and_div_two_pow, low, shr, mask]

theorem mxcsr_bits (x : Nat) : x &&& 0xffc0 = 64 * field x 6 10 := by
  have s := parts x 6 1023 0 (by decide)
  change x &&& 0xffc0 = (x &&& 0) + 64 * (x / 2^6 &&& (2^10-1)) at s
  rw [s, Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.zero_add]
  rfl

theorem cw_bits (x : Nat) : x &&& 0xc3f = (x % 64) + 1024 * field x 10 2 := by
  have s := parts x 10 3 63 (by decide)
  change x &&& 0xc3f = (x &&& (2^6-1)) + 1024*(x / 2^10 &&& (2^2-1)) at s
  rw [s, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem fpcr_bits (x : Nat) :
    x &&& 0x1c09f03 = (x%4) + 256 * field x 8 5 + 32768 * field x 15 1 + 2^22 * field x 22 3 := by
  have a := parts x 22 7 0x9f03 (by decide)
  have b := parts x 15 1 0x1f03 (by decide)
  have c := parts x 8 31 3 (by decide)
  change x &&& 0x1c09f03 = (x &&& 0x9f03) + 2^22 * (x / 2^22 &&& (2^3-1)) at a
  change x &&& 0x9f03 = (x &&& 0x1f03) + 32768 * (x / 2^15 &&& (2^1-1)) at b
  change x &&& 0x1f03 = (x &&& (2^2-1)) + 256 * (x / 2^8 &&& (2^5-1)) at c
  rw [a,b,c]
  simp only [Nat.and_two_pow_sub_one_eq_mod, field]

end ViveProofs.Exports.Floating.Control
