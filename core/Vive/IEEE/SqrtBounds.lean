import Vive.IEEE.Encoding
import Vive.IEEE.Sqrt

namespace Vive.IEEE

private theorem significand_lt {p : Precision} {raw : Raw p} {s n e}
    (decoded : decode p raw = .finite s n e) : n < 2 * p.unit := by
  have pos : 0 < p.unit := Nat.two_pow_pos _
  have fraction := Nat.mod_lt raw.toNat pos
  simp only [decode] at decoded
  split at decoded
  · split at decoded <;> contradiction
  · split at decoded <;> simp only [Number.finite.injEq] at decoded <;> omega

/-- The reference shift to an integer radicand is exact on every finite
    nonzero input. Converting the shift to Nat discards no negative exponent. -/
theorem sqrt_grid_shift_nonneg {p : Precision} {raw : Raw p} {s n e} (hn : n ≠ 0)
    (decoded : decode p raw = .finite s n e) :
    0 ≤ e - 2 * ((Int.ofNat n.log2 + e) / 2 - p.fractionBits) := by
  have lt := significand_lt decoded
  have bits : n.log2 < p.fractionBits + 1 := (Nat.log2_lt hn).2 (by
    simpa [Precision.unit, Nat.pow_succ, Nat.mul_comm] using lt)
  change 0 ≤ e - 2 * (((n.log2 : Int) + e) / 2 - (p.fractionBits : Int))
  have hbits : (n.log2 : Int) ≤ (p.fractionBits : Int) := by omega
  omega

end Vive.IEEE
