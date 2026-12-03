-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.Normalize

/-!
# Normal, special and NaN paths of the binary16 widening formula

For a normal, adding the bias offset to the shifted magnitude gives
the declared binary32 fields. For a special value, the fraction is
shifted separately. A strict magnitude comparison detects every NaN
of either sign. Setting bit 22 preserves the entire lower payload,
including the bits of a signaling input, under the quiet policy.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion.Binary16 (align tiny special normal sign magnitude adjust widths)
open Conversion.Scaling (natural minus plus times mask join bit setBit)
open Floating (Fields)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {s m : Term} {v : Fields}

private theorem exceptional_raw (v : Fields) : exceptional .raw v = ⟨v.negative, 255, v.fraction*2^13⟩ := by
  unfold exceptional
  split
  · rename_i zero
    simp [zero]
  · rfl

theorem special_eval (hs : natural env s = sign32 v) (hm : natural env m = mag16 v)
    (edge : v.exponent = 31) (small : v.fraction < 1024) : natural env (special s m) = pattern .raw v := by
  have inf := join hs (show natural env (.lit 0x7f800000) = 255*2^23 from rfl) (sign_aligned v) (by decide)
  have lo : natural env (.bin .band m (.lit 0x3ff)) = v.fraction := by
    rw [mask (n := 10) rfl, hm]
    unfold mag16
    omega
  have frac := times lo (show natural env (.lit 13) = 13 from rfl) (by decide) (by omega)
  have sig := sign_aligned v
  have both := join inf frac (n := 23) (by omega) (by omega)
  change natural env (special s m) = _ at both
  rw [both]
  unfold pattern
  rw [extend, if_neg (by omega), if_pos edge, exceptional_raw]
  rfl

theorem normal_eval (hs : natural env s = sign32 v) (hm : natural env m = mag16 v)
    (low : v.exponent ≠ 0) (high : v.exponent < 31) (small : v.fraction < 1024) :
    natural env (normal s m) = pattern .raw v := by
  have mag : mag16 v < 31744 := by unfold mag16; omega
  have shifted := times hm (show natural env (.lit 13) = 13 from rfl) (by decide) (by omega)
  have biased := plus shifted (show natural env (.lit 0x38000000) = 112 * 2^23 from rfl) (by omega)
  have both := join hs biased (sign_aligned v) (by omega)
  change natural env (normal s m) = _ at both
  rw [both]
  unfold pattern
  rw [extend, if_neg low, if_neg (by omega)]
  change sign32 v + ((v.exponent * 1024 + v.fraction) * 2^13 + 112 * 2^23) =
    sign32 v + (v.exponent + 112) * 2^23 + v.fraction * 2^13
  omega

private theorem same (mode : Policy) (h : ¬(v.exponent = 31 ∧ v.fraction ≠ 0)) :
    pattern mode v = pattern .raw v := by
  unfold pattern extend
  by_cases high : v.exponent = 31
  · have zero : v.fraction = 0 := by omega
    simp [high, exceptional, zero]
  · simp only [high, ↓reduceIte]

private theorem payload (high : v.exponent = 31) (pos : v.fraction ≠ 0) (small : v.fraction < 1024) :
    pattern .raw v % 2^22 + 2^22 * (2 * (pattern .raw v / 2^22 / 2) + 1) = pattern .quiet v := by
  simp only [pattern, extend, high, exceptional, pos, Nat.reduceEqDiff, ↓reduceIte]
  let raw := sign32 v + 255*2^23 + v.fraction*2^13
  change raw % 2^22 + 2^22 * (2 * (raw / 2^22 / 2) + 1) = sign32 v + 255*2^23 + (512 + v.fraction % 512)*2^13
  have align := sign_aligned v
  unfold raw
  omega

theorem adjust_eval (mode : Policy) (h : valid v) (hm : natural env m = mag16 v)
    (hy : natural env y = pattern .raw v) : natural env (adjust mode m y) = pattern mode v := by
  change v.exponent ≤ 31 ∧ v.fraction < 1024 at h
  have test : (Test.ofCmp .lt (.lit 0x7c00) m).holds env ↔ v.exponent = 31 ∧ v.fraction ≠ 0 := by
    change 31744 < natural env m ↔ _
    rw [hm]
    unfold mag16
    omega
  by_cases isNaN : v.exponent = 31 ∧ v.fraction ≠ 0
  · cases mode with
    | raw => exact hy
    | quiet =>
      simp only [natural, adjust, Term.eval_choose, test, if_pos isNaN]
      change natural env (.bin .bor y (.lit 0x400000)) = _
      rw [setBit (n := 22) rfl, hy]
      exact payload isNaN.1 isNaN.2 h.2
    | canonical =>
      simp only [natural, adjust, Term.eval_choose, test, if_pos isNaN]
      simp only [pattern, extend, isNaN.1, exceptional, isNaN.2, Nat.reduceEqDiff, ↓reduceIte]
      rfl
  · rw [same mode isNaN]
    cases mode <;> simp only [natural, adjust, Term.eval_choose, test, if_neg isNaN] <;> exact hy

end ViveProofs.Arithmetic.Binary16
