-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.IntegerSqrt

/-! Integer square root bounds and the rounding midpoint. -/
namespace Vive.IEEE.IntegerSqrt

/-- Each estimate stays above or equal to the floor. A step that does
    not decrease establishes the opposite inequality. -/
private theorem descend_bounds (bound : n < (x+1)*(x+1)) :
    let r := descend n x
    r*r ≤ n ∧ n < (r+1)*(r+1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    let y := (x + n/x)/2
    rw [descend.eq_def]
    change (let r := if y < x then descend n y else x; r*r ≤ n ∧ n < (r+1)*(r+1))
    split
    · rename_i drops
      apply ih y drops
      let t := n/x+1
      let gap := x-(y+1)
      have h : t+gap ≤ y+1 := by dsimp [t, gap, y] at drops ⊢; omega
      calc
        n < t*x := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt drops)).mp (Nat.lt_add_one _)
        _ = t*(y+1)+t*gap := by rw [← Nat.mul_add, show y+1+gap = x by omega]
        _ ≤ t*(y+1)+(y+1)*gap := Nat.add_le_add_left (Nat.mul_le_mul_right gap (by omega)) _
        _ = (t+gap)*(y+1) := by rw [Nat.add_mul t gap, Nat.mul_comm gap]
        _ ≤ (y+1)*(y+1) := Nat.mul_le_mul_right _ h
    · rename_i done
      have h : x ≤ n/x := by dsimp [y] at done; omega
      exact ⟨Nat.le_trans (Nat.mul_le_mul_right x h) (Nat.div_mul_le_self n x), bound⟩

theorem floor_bounds (n : Nat) :
    floor n * floor n ≤ n ∧ n < (floor n + 1) * (floor n + 1) := by
  let k := n.log2/2+1
  apply descend_bounds
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  calc
    n < 2^(n.log2+1) := Nat.lt_log2_self
    _ ≤ 2^(k+k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (2^k+1)*(2^k+1) := by rw [Nat.pow_add]; exact Nat.mul_le_mul (by omega) (by omega)

theorem rounds_up_iff (n : Nat) :
    nearest n = floor n + 1 ↔ (2 * floor n + 1) * (2 * floor n + 1) < 4 * n := by
  let r := floor n
  have midpoint : (2*r+1)*(2*r+1) = 4*(r*r+r)+1 := by
    simp +arith [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  change (if r*r+r < n then r+1 else r) = r+1 ↔ _
  change _ ↔ (2*r+1)*(2*r+1) < 4*n
  rw [midpoint]; split <;> omega

end Vive.IEEE.IntegerSqrt
