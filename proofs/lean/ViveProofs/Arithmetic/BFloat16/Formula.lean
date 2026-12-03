-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.BFloat16.Round
import ViveProofs.Arithmetic.Conversion.Scale
import Vive.Compiler.Correspondence.Conversion.BFloat16

/-!
# The bfloat16 conversion formulas as authored word computations

Each input is a 64-bit word carrying a 16- or 32-bit pattern.
The masks truncate exactly the intended low bits. The shifted bit
16 gives the parity of the retained half, and the low-word bias
still gives the exact rounded high half across modular additions.
The two magnitude comparisons recognize NaNs of either sign.
Thus the recovered lexical terms implement raw and canonical
widening and the specified nearest-even narrowing.
-/

namespace ViveProofs.Arithmetic.BFloat16

open Vive.Compiler.Correspondence.Lexical (Term)
open Vive.Compiler.Correspondence.Conversion.BFloat16 (chooseNaN lift widened odd biased narrowed)
open Conversion.Scaling (natural divide times)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {x y : Term}

abbrev low16 (x : UInt64) := BitVec.ofNat 16 x.toNat
abbrev low32 (x : UInt64) : Single := BitVec.ofNat 32 x.toNat

def wide (canonical : Bool) (x : Raw) := if canonical then widenCanonical x else widen x

private theorem mask (h : UInt64.toNat m = 2^n-1) :
    natural env (.bin .band x (.lit m)) = natural env x % 2^n := by
  change (x.eval env &&& m).toNat = _
  rw [UInt64.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

private theorem add (x y : Term) :
    natural env (.bin .add x y) = (natural env x + natural env y) % 2^64 :=
  UInt64.toNat_add ..

private theorem right (x : Term) : natural env (.bin .shr x (.lit 16)) = natural env x / 65536 :=
  divide (x := x) (y := .lit 16) (b := 16) rfl rfl (by decide)

private theorem choose_bits (h : UInt64.toNat m = 2^n-1) :
    natural env (chooseNaN m high special x y) =
      if high.toNat < natural env x % 2^n then special.toNat else natural env y := by
  unfold chooseNaN natural
  rw [Term.eval_choose]
  change (if high.toNat < natural env (.bin .band x (.lit m)) then special else y.eval env).toNat = _
  rw [mask h]
  split <;> rfl

theorem nan16_test (x : UInt64) : 0x7f80 < x.toNat % 2^15 ↔ nan (low16 x) := by
  change _ ↔ (x.toNat % 2^16) / 128 % 256 = 255 ∧ (x.toNat % 2^16) % 128 ≠ 0
  omega

theorem nan32_test (x : UInt64) : 0x7f800000 < x.toNat % 2^31 ↔ nan32 (low32 x) := by
  change _ ↔ (x.toNat % 2^32) / 2^23 % 256 = 255 ∧ (x.toNat % 2^32) % 2^23 ≠ 0
  omega

theorem lift_eval (x : Term) : natural env (lift x) = (widen (low16 (x.eval env))).toNat := by
  have lo : natural env (.bin .band x (.lit 0xffff)) = natural env x % 2^16 := mask rfl
  have count : natural env (.lit 16) = 16 := rfl
  rw [widen_pattern]
  exact times lo count (by decide) (by omega)

theorem widened_eval (flag : Bool) (x : Term) :
    natural env (widened flag x) = (wide flag (low16 (x.eval env))).toNat := by
  cases flag with
  | false => exact lift_eval x
  | true =>
    simp only [wide, widened, ↓reduceIte]
    rw [choose_bits (n := 15) (by rfl), lift_eval]
    change (if 0x7f80 < (x.eval env).toNat % 2^15 then _ else _) = _
    simp only [nan16_test, widenCanonical]
    split <;> rfl

theorem odd_eval (x : Term) : natural env (odd x) = (low32 (x.eval env)).toNat / 65536 % 2 := by
  rw [odd, right]
  change (x.eval env &&& 0x10000).toNat / 2^16 = _
  rw [UInt64.toNat_and, Nat.and_div_two_pow]
  change ((x.eval env).toNat / 2^16 &&& 1) = ((x.eval env).toNat % 2^32) / 65536 % 2
  rw [Nat.and_one_is_mod]
  omega

theorem biased_eval (x : Term) :
    natural env (biased x) / 65536 = nearest (low32 (x.eval env)).toNat % 2^16 := by
  rw [biased, mask (n := 32) (by rfl), add, add, odd_eval]
  change (((((x.eval env).toNat + 32767) % 2^64 + ((x.eval env).toNat % 2^32) / 65536 % 2) % 2^64) % 2^32)
    / 65536 = nearest ((x.eval env).toNat % 2^32) % 2^16
  unfold nearest
  omega

theorem narrowed_eval (x : Term) : natural env (narrowed x) = (narrow (low32 (x.eval env))).toNat := by
  rw [narrowed, right, choose_bits (n := 31) (by rfl)]
  change (if 0x7f800000 < (x.eval env).toNat % 2^31 then _ else _) / 65536 = _
  simp only [nan32_test, narrow]
  split <;> first | rfl | exact biased_eval x

end ViveProofs.Arithmetic.BFloat16
