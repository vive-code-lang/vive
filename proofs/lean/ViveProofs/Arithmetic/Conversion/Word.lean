-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Terms

/-!
# Evaluating exact word terms in natural numbers

Unwrapped sums, differences and shifts calculate the corresponding
natural number when it fits. Masks extract lower bits, and a union
of nonoverlapping high and low fields is their sum. The one-bit
operations give the arithmetic interpretations of selecting a sign
and setting the quiet bit in a payload.
-/

namespace ViveProofs.Arithmetic.Conversion

namespace Scaling

open Vive.Compiler.Correspondence.Lexical (Term Test)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {x y : Term} {a b : Nat}

abbrev natural (env : Vive.Compiler.Correspondence.Lexical.Inputs) (x : Term) := (x.eval env).toNat

theorem minus (hx : natural env x = a) (hy : natural env y = b) (enough : b ≤ a) :
    natural env (.bin .sub x y) = a - b := by
  change (x.eval env - y.eval env).toNat = _
  have hi := (x.eval env).toNat_lt
  rw [UInt64.toNat_sub]
  unfold natural at hx hy
  omega

theorem plus (hx : natural env x = a) (hy : natural env y = b) (fits : a+b < 2^64) :
    natural env (.bin .add x y) = a + b := by
  change (x.eval env + y.eval env).toNat = _
  rw [UInt64.toNat_add]
  unfold natural at hx hy
  omega

theorem divide (hx : natural env x = a) (hy : natural env y = b) (valid : b < 64) :
    natural env (.bin .shr x y) = a / 2^b := by
  change ((x.eval env) >>> (y.eval env % 64)).toNat = _
  unfold natural at hx hy
  simp [UInt64.toNat_shiftRight, UInt64.toNat_mod, Nat.shiftRight_eq_div_pow, hx, hy, Nat.mod_eq_of_lt valid]

theorem times (hx : natural env x = a) (hy : natural env y = b) (valid : b < 64) (fits : a*2^b < 2^64) :
    natural env (.bin .shl x y) = a * 2^b := by
  change ((x.eval env) <<< (y.eval env % 64)).toNat = _
  unfold natural at hx hy
  simp [UInt64.toNat_shiftLeft, UInt64.toNat_mod, Nat.shiftLeft_eq, hx, hy,
    Nat.mod_eq_of_lt valid, Nat.mod_eq_of_lt fits]

theorem mask_of (h : natural env y = 2^n-1) :
    natural env (.bin .band x y) = natural env x % 2^n := by
  change (x.eval env &&& y.eval env).toNat = _
  unfold natural at h
  rw [UInt64.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

theorem mask (h : UInt64.toNat m = 2^n-1) :
    natural env (.bin .band x (.lit m)) = natural env x % 2^n :=
  mask_of h

theorem bit (h : UInt64.toNat m = 2^n) :
    natural env (.bin .band x (.lit m)) = 2^n * (natural env x / 2^n % 2) := by
  change (x.eval env &&& m).toNat = _
  rw [UInt64.toNat_and, h]
  rw [← Nat.mod_add_div ((x.eval env).toNat &&& 2^n) (2^n)]
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow]
  simp [Nat.div_self (Nat.two_pow_pos _), Nat.and_one_is_mod, natural]

theorem join (hx : natural env x = a) (hy : natural env y = b) (high : a % 2^n = 0) (low : b < 2^n) :
    natural env (.bin .bor x y) = a + b := by
  change (x.eval env ||| y.eval env).toNat = _
  unfold natural at hx hy
  rw [UInt64.toNat_or, hx, hy]
  have h : a = 2^n * (a/2^n) := by
    simpa [high] using (Nat.mod_add_div a (2^n)).symm
  rw [h]
  exact (Nat.two_pow_add_eq_or_of_lt low _).symm

theorem join_rev (hx : natural env x = a) (hy : natural env y = b) (high : a % 2^n = 0) (low : b < 2^n) :
    natural env (.bin .bor y x) = a + b := by
  rw [← join hx hy high low]
  change (y.eval env ||| x.eval env).toNat = (x.eval env ||| y.eval env).toNat
  rw [UInt64.toNat_or, UInt64.toNat_or, Nat.or_comm]

private theorem or_one (a : Nat) : a ||| 1 = 2 * (a / 2) + 1 := by
  rw [← Nat.mod_add_div (a ||| 1) (2^1), Nat.or_div_two_pow]
  simp [Nat.add_comm]

theorem setBit (h : UInt64.toNat m = 2^n) :
    natural env (.bin .bor x (.lit m)) =
      natural env x % 2^n + 2^n * (2 * (natural env x / 2^n / 2) + 1) := by
  change (x.eval env ||| m).toNat = _
  rw [UInt64.toNat_or, h]
  rw [← Nat.mod_add_div ((x.eval env).toNat ||| 2^n) (2^n)]
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow]
  simp [Nat.div_self (Nat.two_pow_pos _), or_one, natural]

end Scaling

end ViveProofs.Arithmetic.Conversion
