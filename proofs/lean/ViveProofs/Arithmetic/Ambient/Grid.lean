-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Magnitude

/-!
# Rounding on a binary grid in the caller's mode

The four modes select a rule on magnitudes from the sign of the
result. Nearest includes a midpoint exactly at an even coefficient.
Floor and ceiling use the half-open interval below or above a
coefficient. For an exact n/d with positive denominator, the
integer algorithm selects the unique coefficient in its interval.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating

inductive Mode where
  | nearest | toZero | upward | downward
  deriving DecidableEq, Repr

inductive Direction where
  | nearest | floor | ceil
  deriving DecidableEq, Repr

/-- The upward and downward modes act oppositely on negative
    magnitudes. Toward zero always discards fractional magnitude. -/
def modeDirection : Mode → Bool → Direction
  | .nearest, _ => .nearest
  | .toZero, _ => .floor
  | .upward, negative => if negative then .floor else .ceil
  | .downward, negative => if negative then .ceil else .floor

def Cell (n d q : Nat) : Direction → Prop
  | .nearest => Nearest n d q
  | .floor => d*q ≤ n ∧ n < d*q + d
  | .ceil => n ≤ d*q ∧ d*q < n+d

def coefficient (n d : Nat) : Direction → Nat
  | .nearest => nearestEven n d 0
  | .floor => n / d
  | .ceil => if n % d = 0 then n / d else n / d + 1

theorem coefficient_spec (hd : 0 < d) (dir : Direction) : Cell n d (coefficient n d dir) dir := by
  have := Nat.mod_add_div n d
  have := Nat.mod_lt n hd
  cases dir with
  | nearest =>
    simpa [Cell, coefficient, GridNearest] using nearestEven_spec (n := n) (e := 0) hd
  | floor => simp only [Cell, coefficient]; omega
  | ceil =>
    simp only [Cell, coefficient]
    split
    · omega
    · rw [Nat.mul_succ]; omega

theorem Cell.exact (hd : 0 < d) (q : Nat) (dir : Direction) : Cell (d*q) d q dir := by
  cases dir <;> first | exact Nearest.exact hd | constructor <;> omega

private theorem apart (h : a < b) (d : Nat) : d*a + d ≤ d*b := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left d h

theorem Cell.le (h : Cell n d q dir) (hd : 0 < d) (hi : n ≤ d*r) : q ≤ r := by
  cases dir with
  | nearest => exact Nearest.le h hd hi
  | floor => exact (Nat.mul_le_mul_left_iff hd).mp (Nat.le_trans h.1 hi)
  | ceil =>
    by_cases lt : r < q
    · have := apart lt d
      have := h.2
      omega
    · omega

theorem Cell.ge (h : Cell n d q dir) (hd : 0 < d) (lo : d*r ≤ n) : r ≤ q := by
  cases dir with
  | nearest => exact Nearest.ge h hd lo
  | ceil => exact (Nat.mul_le_mul_left_iff hd).mp (Nat.le_trans lo h.1)
  | floor =>
    by_cases lt : q < r
    · have := apart lt d
      have := h.2
      omega
    · omega

theorem Cell.unique (h : Cell n d q dir) (hd : 0 < d) (other : Cell n d r dir) : q = r := by
  cases dir with
  | nearest => exact Nearest.unique h hd other
  | floor => exact Nat.le_antisymm (other.ge hd h.1) (h.ge hd other.1)
  | ceil => exact Nat.le_antisymm (h.le hd other.1) (other.le hd h.1)

theorem coefficient_iff (hd : 0 < d) : coefficient n d dir = q ↔ Cell n d q dir :=
  ⟨fun eq => eq ▸ coefficient_spec hd _, (coefficient_spec hd _).unique hd⟩

def ScaledCell (dir : Direction) (n d : Nat) (shift : Int) (q : Nat) :=
  Cell (n * 2^shift.toNat) (d * 2^(-shift).toNat) q dir

def scaled (dir : Direction) (n d : Nat) (shift : Int) :=
  coefficient (n * 2^shift.toNat) (d * 2^(-shift).toNat) dir

theorem scaled_iff (hd : 0 < d) : scaled dir n d shift = q ↔ ScaledCell dir n d shift q :=
  coefficient_iff (Nat.mul_pos hd (Nat.two_pow_pos _))

theorem scaled_nearest (hd : 0 < d) : scaled .nearest n d shift = nearestEven n d shift :=
  (scaled_iff hd).mpr (nearestEven_spec hd)

theorem scaled_exact (hd : 0 < d) (exact : n * 2^shift.toNat = d * 2^(-shift).toNat * q) :
    scaled dir n d shift = q := by
  rw [scaled_iff hd, ScaledCell, exact]
  exact Cell.exact (Nat.mul_pos hd (Nat.two_pow_pos _)) q dir

theorem bounds (g : Grid p n d t e) (hd : 0 < d) (c : ScaledCell dir n d (gridShift p t e) q) :
    q ≤ 2*p.unit ∧ (q < p.unit → e = 1-p.bias) := by
  have den := Nat.mul_pos hd (Nat.two_pow_pos (-(gridShift p t e)).toNat)
  refine ⟨Cell.le c den (Nat.le_of_lt g.upper), fun low => ?_⟩
  by_cases bottom : e = 1 - p.bias
  · exact bottom
  · exact (Nat.not_lt_of_ge (Cell.ge c den (g.lower bottom)) low).elim

end ViveProofs.Arithmetic.Ambient
