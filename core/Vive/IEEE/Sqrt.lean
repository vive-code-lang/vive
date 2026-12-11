-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.IntegerSqrt

/-! Integer square root bounds and the rounding midpoint. -/
namespace Vive.IEEE.IntegerSqrt

theorem floor_bounds (n : Nat) :
    floor n * floor n ≤ n ∧ n < (floor n + 1) * (floor n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [floor.eq_def]
    split
    · subst n; decide
    · rename_i nonzero
      obtain ⟨low, high⟩ := ih (n / 4) (by omega)
      let r := floor (n / 4)
      change r * r ≤ n / 4 at low
      change n / 4 < (r + 1) * (r + 1) at high
      have left : (2 * r) * (2 * r) ≤ n := by
        rw [Nat.mul_mul_mul_comm]; omega
      have right : n < (2 * r + 2) * (2 * r + 2) := by
        rw [show 2 * r + 2 = 2 * (r + 1) by omega, Nat.mul_mul_mul_comm]; omega
      let candidate := if (2*r+1)*(2*r+1) ≤ n then 2*r+1 else 2*r
      change candidate * candidate ≤ n ∧ n < (candidate+1) * (candidate+1)
      dsimp only [candidate]
      by_cases odd : (2*r+1)*(2*r+1) ≤ n
      · simp only [if_pos odd]; exact ⟨odd, right⟩
      · simp only [if_neg odd]; exact ⟨left, Nat.lt_of_not_ge odd⟩

theorem rounds_up_iff (n : Nat) :
    nearest n = floor n + 1 ↔ (2 * floor n + 1) * (2 * floor n + 1) < 4 * n := by
  let r := floor n
  have midpoint : (2*r+1)*(2*r+1) = 4*(r*r+r)+1 := by
    simp +arith [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  change (if r*r+r < n then r+1 else r) = r+1 ↔ _
  change _ ↔ (2*r+1)*(2*r+1) < 4*n
  rw [midpoint]; split <;> omega

end Vive.IEEE.IntegerSqrt
