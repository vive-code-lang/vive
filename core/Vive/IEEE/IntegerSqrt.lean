-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Exact integer square root and nearest rounding. -/
namespace Vive.IEEE.IntegerSqrt

/-- Dropping a base-four digit halves the root. Its next bit is determined
    by comparing the odd candidate's square to the original radicand. -/
def floor (n : Nat) : Nat :=
  if _ : n = 0 then 0 else
    let even := 2 * floor (n / 4)
    if (even + 1) * (even + 1) ≤ n then even + 1 else even
termination_by n
decreasing_by omega

/-- An integer radicand cannot equal the square of a half-integer. -/
def nearest (n : Nat) : Nat :=
  let r := floor n
  if r * r + r < n then r + 1 else r

end Vive.IEEE.IntegerSqrt
