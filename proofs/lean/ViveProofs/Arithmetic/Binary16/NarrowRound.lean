-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Narrow16
import ViveProofs.Arithmetic.Floating.Bias
import ViveProofs.Arithmetic.Conversion.Word

/-!
# The library bias and shift implement one nearest-even rounding

The preserved parity bit may be taken from a different word before
subtracting an even multiple of the grid spacing. All additions and
the subtraction of one are in range. The final right shift matches
the quotient in `Floating.roundBits`, including variable shifts on
the subnormal path.
-/

namespace ViveProofs.Arithmetic.Binary16

open Floating (roundBits)
open Vive.Compiler.Correspondence.Lexical (Term)
open Vive.Compiler.Correspondence.Conversion.Binary16
open Conversion.Scaling (natural times divide plus minus mask)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs}

theorem power_eval (count : natural env shift = k) (bound : k < 64) :
    natural env (Narrow.weight shift) = 2^k := by
  have fit : 1 * 2^k < 2^64 := by simpa using Nat.pow_lt_pow_of_lt (by decide : 1 < 2) bound
  rw [Narrow.weight, times (show natural env (.lit 1) = 1 from rfl) count bound fit, Nat.one_mul]

theorem previous_eval (value : natural env x = a) (pos : 0 < a) :
    natural env (Narrow.previous x) = a - 1 := minus value (by rfl) pos

theorem midpoint_eval (count : natural env shift = k) (pos : 0 < k) (bound : k < 64) :
    natural env (Narrow.middle shift) = 2^(k-1) :=
  power_eval (previous_eval count pos) (by omega)

theorem round_eval (value : natural env n = a) (small : a < 2^63)
    (count : natural env shift = k) (pos : 0 < k) (bound : k < 64)
    (same : natural env parity / 2^k % 2 = a / 2^k % 2) :
    natural env (Narrow.rounded n parity shift) = roundBits a k := by
  let odd := Term.bin .band (.bin .shr parity shift) (.lit 1)
  have retained : natural env odd = a / 2^k % 2 := by
    unfold odd
    rw [mask (n := 1) rfl, divide rfl count bound]
    exact same
  have mid := midpoint_eval count pos bound
  have high : 2^(k-1) ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
  have nz := Nat.two_pow_pos (k-1)
  have sum := plus value mid (by omega)
  have prev := previous_eval sum (by omega)
  have adjusted := plus prev retained (by omega)
  have nval := divide adjusted count bound
  change natural env (Narrow.rounded n parity shift) = _ at nval
  rw [nval, show a + 2^(k-1) - 1 = a + (2^(k-1)-1) by omega]
  rfl

end ViveProofs.Arithmetic.Binary16
