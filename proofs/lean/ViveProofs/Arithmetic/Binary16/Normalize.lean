-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.Widen
import ViveProofs.Arithmetic.Conversion.Word

/-!
# Exact subnormal normalization in the authored binary16 widening

The magnitude on this edge is the positive fraction. Its leading
one is at index k below 10, so the leading-zero instruction yields
63 − k. After the alignment shift the binary32 significand lies
in [2²³, 2²⁴). Its leading one carries into the exponent field of
the authored sum. Each intermediate operation fits in the carrier.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion.Binary16 (align tiny special normal sign magnitude adjust widths)
open Conversion.Scaling (natural minus plus times mask join bit setBit)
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
    natural env (align m) = 10 - f.log2 := by
  have k := tiny_index pos small
  have nz : m.eval env ≠ 0 := by intro h; simp [natural, h] at hm; omega
  have zeros : natural env (.count .high m) = 63 - f.log2 := by
    change (Vive.BitEnd.high.count (m.eval env)).toNat = _
    unfold natural at hm
    simp [Vive.BitEnd.count, nz, hm]
    omega
  rw [align, minus zeros (show natural env (.lit 53) = 53 from rfl) (by omega)]
  omega

theorem tiny_eval (hs : natural env s = sign32 v) (hm : natural env m = v.fraction) (low : v.exponent = 0)
    (pos : v.fraction ≠ 0) (small : v.fraction < 1024) : natural env (tiny s m) = pattern .raw v := by
  let d := align m
  let e := Term.bin .sub (.lit 112) d
  let f := Term.bin .add d (.lit 13)
  let k := v.fraction.log2
  have lt : k < 10 := tiny_index pos small
  have bounds : 2^23 ≤ v.fraction * 2^(23-k) ∧ v.fraction * 2^(23-k) < 2^24 := normalized pos small
  have count : natural env d = 10-k := align_eval hm pos small
  have exp : natural env e = 102+k := by
    rw [show natural env e = 112 - (10-k) from minus (a := 112) rfl count (by omega)]
    omega
  have frac : natural env f = 23-k := by
    rw [show natural env f = (10-k) + 13 from plus count (b := 13) rfl (by omega)]
    omega
  have prior := times exp (show natural env (.lit 23) = 23 from rfl) (by decide) (by omega)
  have high := times hm frac (by omega) (by omega)
  have mag := plus prior high (by omega)
  have both := join hs mag (sign_aligned v) (by omega)
  change natural env (tiny s m) = _ at both
  rw [both]
  unfold pattern
  simp only [extend, low, pos, ↓reduceIte]
  change _ = sign32 v + (103+k)*2^23 + (v.fraction*2^(23-k)-2^23)
  omega

end ViveProofs.Arithmetic.Binary16
