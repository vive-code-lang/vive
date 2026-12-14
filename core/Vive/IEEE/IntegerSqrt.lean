-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Exact integer square root and nearest rounding. -/
namespace Vive.IEEE.IntegerSqrt

/-- Newton iteration from above the root. Stop on the first
    nondecreasing step, including oscillation between adjacent integers. -/
def descend (n x : Nat) : Nat :=
  let y := (x + n / x) / 2
  if _ : y < x then descend n y else x
termination_by x

/-- The square of this power of two is greater than n. -/
def floor (n : Nat) := descend n (1 <<< (n.log2 / 2 + 1))

/-- An integer radicand cannot equal the square of a half-integer. -/
def nearest (n : Nat) : Nat :=
  let r := floor n
  if r * r + r < n then r + 1 else r

end Vive.IEEE.IntegerSqrt
