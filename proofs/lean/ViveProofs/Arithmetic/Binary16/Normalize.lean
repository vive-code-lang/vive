-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.Widen
import ViveProofs.Arithmetic.Conversion.Word

/-!
# Exact subnormal normalization in the authored binary16 widening

For a positive binary16 fraction with leading bit k, the binary32
exponent is 103 + k. Shifting by 63 − k aligns the leading one to
the top of the word. The next shift drops it, leaving the 23-bit
fraction above 41 zero bits.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.Compiler.Correspondence.Lexical (Term)
open Vive.Compiler.Correspondence.Conversion.Binary16 (align tiny sign magnitude)
open Conversion.Scaling (natural minus times divide mask join bit)
open Floating (Fields)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {s m : Term} {v : Fields}

abbrev low16 (x : UInt64) := BitVec.ofNat 16 x.toNat
abbrev sign32 (v : Fields) := if v.negative then 2^31 else 0
abbrev mag16 (v : Fields) := v.exponent * 1024 + v.fraction
abbrev pattern (mode : Policy) (v : Fields) := Floating.encoding .binary32 (extend mode v)

theorem sign_aligned (v : Fields) : sign32 v % 2^31 = 0 := by unfold sign32; split <;> decide

theorem magnitude_eval (x : Term) : natural env (magnitude x) = mag16 (fields (low16 (x.eval env))) := by
  rw [magnitude, mask (n := 15) rfl]
  change (x.eval env).toNat % 2^15 = (x.eval env).toNat % 2^16 / 1024 % 32 * 1024 + (x.eval env).toNat % 2^16 % 1024
  omega

theorem sign_eval (x : Term) : natural env (sign x) = sign32 (fields (low16 (x.eval env))) := by
  have top : natural env (.bin .band x (.lit 0x8000)) = 2^15 * (natural env x / 2^15 % 2) := bit rfl
  have count : natural env (.lit 16) = 16 := rfl
  rw [sign, times top count (by decide) (by omega)]
  change (2^15 * (natural env x / 2^15 % 2)) * 2^16 = if decide (2^15 ≤ natural env x % 2^16) then 2^31 else 0
  simp only [decide_eq_true_eq]
  split <;> omega

theorem align_eval (hm : natural env m = f) (pos : f ≠ 0) (small : f < 1024) :
    natural env (align m) = 63 - f.log2 := by
  have k := tiny_index pos small
  have nz : m.eval env ≠ 0 := by intro h; simp [natural, h] at hm; omega
  change (Vive.BitEnd.high.count (m.eval env)).toNat = _
  unfold natural at hm
  simp [Vive.BitEnd.count, nz, hm]
  omega

theorem tiny_eval (hs : natural env s = sign32 v) (hm : natural env m = v.fraction) (low : v.exponent = 0)
    (pos : v.fraction ≠ 0) (small : v.fraction < 1024) : natural env (tiny s m) = pattern .raw v := by
  let d := align m
  let k := v.fraction.log2
  have lt : k < 10 := tiny_index pos small
  have bounds : 2^23 ≤ v.fraction * 2^(23-k) ∧ v.fraction * 2^(23-k) < 2^24 := normalized pos small
  have count : natural env d = 63-k := align_eval hm pos small
  have exp : natural env (.bin .sub (.lit 166) d) = 103+k := by
    rw [minus (show natural env (.lit 166) = 166 from rfl) count (by omega)]
    omega
  have scale : v.fraction * 2^(63-k) = v.fraction * 2^(23-k) * 2^40 := by
    rw [show 63-k = (23-k)+40 by omega, Nat.pow_add, Nat.mul_assoc]
  have top := times hm count (by omega) (by rw [scale]; omega)
  have rest : natural env (.bin .shl (.bin .shl m d) (.lit 1)) =
      (v.fraction * 2^(23-k) - 2^23) * 2^41 := by
    change ((Term.bin .shl m d).eval env <<< (1 : UInt64)).toNat = _
    unfold natural at top
    rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, top, scale, show UInt64.toNat 1 % 64 = 1 from rfl]
    omega
  have frac := divide rest (show natural env (.lit 41) = 41 from rfl) (by decide)
  rw [Nat.mul_div_cancel _ (by decide)] at frac
  have prior := times exp (show natural env (.lit 23) = 23 from rfl) (by decide) (by omega)
  have hi := join hs prior (sign_aligned v) (by omega)
  rw [tiny, join (n := 23) hi frac (by have := sign_aligned v; omega) (by omega)]
  unfold pattern
  simp only [extend, low, pos, ↓reduceIte]
  rfl

end ViveProofs.Arithmetic.Binary16
