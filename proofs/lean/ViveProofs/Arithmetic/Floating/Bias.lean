-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Nearest

/-!
# Round a significand with a parity-dependent right-shift bias

For a positive shift, the bias is halfway minus one plus the last
retained bit. A quotient and remainder determine if the addition
carries into that bit. The result is the unique integer in the
round-to-nearest cell, including ties to the even neighbor.
The exact, zero and parity-preserving translation cases follow
from this same characterization.
-/

namespace ViveProofs.Arithmetic.Floating

def roundBits (n k : Nat) := (n + (2^(k-1)-1) + (n/2^k)%2) / 2^k

private theorem rounded (n d h : Nat) (doubled : d = 2*h) (pos : 0 < h) :
    Nearest n d ((n + (h-1) + (n/d)%2) / d) := by
  let q := n/d
  let r := n%d
  let b := h-1 + q%2
  have ident : r + d*q = n := Nat.mod_add_div ..
  have residue : r < d := Nat.mod_lt n (by omega)
  have bias : b < d := by dsimp [b]; omega
  have recombine : (n + (h-1) + (n/d)%2) / d = q + (r+b)/d := by
    rw [← Nat.mul_add_div (by omega)]
    congr 1
    unfold b
    change n + (h-1) + q%2 = _
    omega
  rw [recombine]
  by_cases carry : r+b < d
  · rw [Nat.div_eq_of_lt carry, Nat.add_zero]
    unfold b at carry
    constructor <;> omega
  · have one : (r+b)/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [one]
    unfold b at carry
    constructor <;> simp only [Nat.mul_succ] <;> omega

theorem roundBits_spec (n : Nat) (pos : 0 < k) : Nearest n (2^k) (roundBits n k) := by
  apply rounded n (2^k) (2^(k-1)) _ (Nat.two_pow_pos _)
  rw [Nat.mul_comm, ← Nat.pow_succ, show (k-1).succ = k by omega]

theorem roundBits_iff (pos : 0 < k) : roundBits n k = q ↔ Nearest n (2^k) q :=
  ⟨fun h => h ▸ roundBits_spec n pos, (roundBits_spec n pos).unique (Nat.two_pow_pos _)⟩

theorem roundBits_exact (n : Nat) (pos : 0 < k) : roundBits (n * 2^k) k = n := by
  rw [roundBits_iff pos, Nat.mul_comm]
  exact Nearest.exact (Nat.two_pow_pos _)

theorem roundBits_zero (pos : 0 < k) : roundBits n k = 0 ↔ 2*n ≤ 2^k := by
  rw [roundBits_iff pos]
  constructor
  · intro h
    simpa using h.upper
  · intro h
    constructor <;> simp [h]

theorem Nearest.translate (h : Nearest n d q) (even : k%2 = 0) : Nearest (d*k+n) d (k+q) := by
  have lo := h.lower
  have hi := h.upper
  constructor <;> rw [Nat.mul_add d]
  · omega
  · omega
  · intro tie
    have := h.tie (by omega)
    omega

theorem roundBits_translate (pos : 0 < k) (even : u%2 = 0) :
    roundBits (2^k*u+n) k = u + roundBits n k :=
  (roundBits_iff pos).mpr ((roundBits_spec n pos).translate even)

end ViveProofs.Arithmetic.Floating
