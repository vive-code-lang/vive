-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Decimal.Ratio

/-!
# Proving the decimal shortcut results from binary rounding cells

When the exact positive ratio lies below half of the minimum
subnormal, the bottom binary grid rounds it to zero. At or beyond
the binade above the largest normal, the selected grid produces
infinity. These results satisfy the same rounding specification
as a call to the integer packer. The original sign is retained.
-/

namespace ViveProofs.Arithmetic.Floating.Decimal

open Vive.IEEE (Precision Raw zero infinity nearestEven pack ofDecimal)

variable {p : Precision} {n d : Nat}

private theorem zero_fields (p : Precision) (sign : Bool) : unpack p (zero p sign) = ⟨sign,0,0⟩ :=
  unpack_encode (p := p) (v := ⟨sign,0,0⟩) ⟨Nat.zero_le _, unit_pos p⟩

private theorem inf_fields (p : Precision) (sign : Bool) : unpack p (infinity p sign) = ⟨sign,p.special,0⟩ :=
  unpack_encode (p := p) (v := ⟨sign,p.special,0⟩) ⟨Nat.le_refl _, unit_pos p⟩

theorem zero_spec (zero_ : n = 0) : Rounded p sign n d 0 (zero p sign) := by
  rw [Rounded, zero_fields]
  exact .zero zero_

theorem underflows (h : n * 2^bottom p < d) : Rounded p sign n d 0 (zero p sign) := by
  by_cases z : n = 0
  · exact zero_spec z
  have bias := bias_pos p
  let e := 1-p.bias
  have lower : Below n d (-(bottom p : Int)) := by simpa [Below] using h
  have grid : Grid p n d 0 e := ⟨Int.le_refl _, Or.inl rfl, lower.mono (by unfold bottom e; omega)⟩
  let k := gridShift p 0 e
  have left : k.toNat + 1 = bottom p := by unfold k gridShift e bottom; omega
  have right : (-k).toNat = 0 := by unfold k gridShift e; omega
  have bound : 2*(n*2^k.toNat) ≤ d := by
    rw [← left, Nat.pow_succ, ← Nat.mul_assoc] at h
    omega
  have nearest : GridNearest n d k 0 := by
    simp only [GridNearest, right, Nat.pow_zero, Nat.mul_one]
    constructor <;> omega
  rw [Rounded, zero_fields]
  exact .positive (Nat.pos_of_ne_zero z) grid nearest (.subnormal rfl (unit_pos p))

theorem overflows (h : d * 2^top p ≤ n) (hd : 0 < d) : Rounded p sign n d 0 (infinity p sign) := by
  have nz : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos hd (Nat.two_pow_pos _)) h
  have reach : ¬ Below n d (top p) := by simpa [Below] using h
  have bias := bias_pos p
  let e := max (1 - p.bias) (Vive.IEEE.logRatio n d + 0)
  have grid : Grid p n d 0 e := grid_spec p 0 nz hd
  have beyond : p.bias < e := by
    by_cases large : p.bias < e
    · exact large
    exact (reach (grid.2.2.mono (by unfold top; omega))).elim
  rw [Rounded, inf_fields]
  exact .positive nz grid (nearestEven_spec hd) (.overflow (.inl beyond))

def Result (p : Precision) (sign : Bool) (n : Nat) (e : Int) (raw : Raw p) :=
  Rounded p sign (numerator n e) (divisor e) 0 raw

/-- Equivalent implementation of the uniform nearest-even
    specification on a nonempty significant digit sequence. -/
def fast (p : Precision) (sign : Bool) (w n : Nat) (e : Int) :=
  if order w e < -(lower p : Int) then zero p sign
  else if (upper p : Int) < order w e then infinity p sign
  else pack p sign (numerator n e) (divisor e) 0

theorem fast_spec (range : Span w n) : Result p sign n e (fast p sign w n e) := by
  unfold fast
  split
  · exact underflows (small range (by assumption))
  split
  · exact overflows (large range (by assumption)) (divisor_pos _)
  · exact pack_spec _ _ _ _ _ (divisor_pos _)

theorem Result.unique (h : Result p sign n e a) (g : Result p sign n e b) : a = b :=
  Rounded.unique h (divisor_pos _) g

end ViveProofs.Arithmetic.Floating.Decimal
