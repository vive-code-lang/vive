-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.BFloat16.Formula
import ViveProofs.Arithmetic.Conversion.Library

/-!
# VC-001 · The public bfloat16 conversion workers

These return theorems bind the bfloat16 field laws to
the selected procedures from captured source files. They apply to
the underlying single-word routines and the public module wrappers
that forward through imported workers. Each conversion succeeds on
every input word, uses only the indicated low bits, preserves the
caller memory and writes the exact encoding to its result slot.
-/

namespace ViveProofs.Arithmetic.BFloat16

open Vive.Core
open Conversion (WordLaw File Returned)
open Vive.Compiler.Correspondence.Conversion (Schema)

abbrev widening := Vive.Compiler.Correspondence.Conversion.BFloat16.widen
abbrev narrowing := Vive.Compiler.Correspondence.Conversion.BFloat16.narrow

def wideWord (canonical : Bool) (w : UInt64) := (wide canonical (low16 w)).toNat
def narrowWord (w : UInt64) := (narrow (low32 w)).toNat

theorem widen_law (mode : Bool) : WordLaw (widening mode) (wideWord mode) :=
  ⟨rfl, rfl, fun _ => ⟨_, rfl, widened_eval mode (.input 0)⟩⟩

theorem narrow_law : WordLaw narrowing narrowWord := ⟨rfl, rfl, fun _ => ⟨_, rfl, narrowed_eval (.input 0)⟩⟩

/-- Both widening functions succeed for every word. The result
    retains the low halfword as the high half of binary32, with
    either payload preservation or the specified canonical NaN. -/
theorem widen_result (cert : File files name (widening mode)) (w : UInt64) :
    Returned cert.translation.selected.graph cert.proc policy m (extra+cert.spec.program.fuel) w (wideWord mode w) :=
  cert.returns (widen_law mode) w

/-- The stored result is the unique nearest-even bfloat16 encoding,
    with canonical quiet NaN for any NaN input. -/
theorem narrow_result (cert : File files name narrowing) (w : UInt64) :
    ∃ bits, Narrows (source (low32 w)) (fields bits) ∧
      Returned cert.translation.selected.graph cert.proc policy m (extra+cert.spec.program.fuel) w bits.toNat :=
  ⟨narrow (low32 w), narrow_spec _, cert.returns narrow_law w⟩

/-- Binary32 zeros and subnormals narrow to a zero of their original sign.
    Other inputs use the ordinary nearest-even conversion. -/
def flush (x : Single) : Raw :=
  if (source x).exponent = 0 then
    if (source x).negative then 0x8000 else 0
  else narrow x

def flushWord (w : UInt64) := (flush (low32 w)).toNat

private def signBit : Vive.Compiler.Correspondence.Lexical.Term :=
  .bin .band (.bin .shr (.input 0) (.lit 16)) (.lit 0x8000)

def flushing : Schema :=
  let exponent := .bin .band (.input 0) (.lit 0x7f800000)
  ⟨.word, .word, .branch (.ofCmp .eq exponent (.lit 0)) (.accept (.word signBit)) narrowing.tree⟩

private theorem field_mask (x width start : Nat) :
    x &&& ((2^width-1) * 2^start) = 2^start * (x / 2^start % 2^width) := by
  rw [← Nat.div_add_mod (x &&& _) (2^start)]
  rw [Nat.and_div_two_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos start), Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_mod_two_pow, Nat.mul_mod_left, Nat.and_zero, Nat.add_zero]

private theorem sign_eval (w : UInt64) :
    ((w >>> 16) &&& 0x8000).toNat = if (source (low32 w)).negative then 0x8000 else 0 := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  change (w.toNat / 2^16) &&& ((2^1-1) * 2^15) = if w.toNat % 2^32 / 2^31 == 1 then _ else _
  rw [field_mask]
  split <;> simp_all <;> omega

theorem flush_law : WordLaw flushing flushWord := by
  refine ⟨rfl, rfl, fun w => ?_⟩
  have test : (w &&& 0x7f800000).toNat = 0 ↔ (source (low32 w)).exponent = 0 := by
    rw [UInt64.toNat_and]
    change w.toNat &&& ((2^8-1)*2^23) = 0 ↔ w.toNat % 2^32 / 2^23 % 256 = 0
    rw [field_mask]
    omega
  change ∃ y, (if (w &&& 0x7f800000).toNat = 0 then
    some (Reference.Value.word ((w >>> 16) &&& 0x8000)) else
      narrowing.tree.eval _) = some (.word y) ∧ y.toNat = flushWord w
  simp only [test, flushWord, flush]
  split
  · refine ⟨_, rfl, ?_⟩
    rw [sign_eval]
    split <;> rfl
  · exact narrow_law.value w

theorem flush_result (cert : File files name flushing) (w : UInt64) :
    Returned cert.translation.selected.graph cert.proc policy m (extra+cert.spec.program.fuel) w (flushWord w) :=
  cert.returns flush_law w

/-- Change only the canonical NaN for negative binary32 NaNs. -/
def signedWord (w : UInt64) :=
  if nan32 (low32 w) ∧ (source (low32 w)).negative then 0xffc0 else narrowWord w

def signedNarrowing : Schema :=
  let rounded := Vive.Compiler.Correspondence.Conversion.BFloat16.narrowed (.input 0)
  ⟨.word, .word, .accept (.word (.bin .bor rounded signBit))⟩

theorem signed_law : WordLaw signedNarrowing signedWord := by
  refine ⟨rfl, rfl, fun w => ⟨_, rfl, ?_⟩⟩
  let rounded := Vive.Compiler.Correspondence.Conversion.BFloat16.narrowed (.input 0)
  have scalar : (rounded.eval (fun _ => w)).toNat = narrowWord w := narrowed_eval _
  change (rounded.eval (fun _ => w) ||| ((w >>> 16) &&& 0x8000)).toNat = _
  rw [UInt64.toNat_or, scalar, sign_eval, signedWord]
  cases neg : (source (low32 w)).negative
  · simp
  simp only [↓reduceIte, and_true]
  by_cases special : nan32 (low32 w)
  · rw [if_pos special, narrowWord, narrow, if_pos special]
    rfl
  rw [if_neg special]
  have low : 2^15 ≤ narrowWord w := by
    apply of_decide_eq_true
    change (fields (narrow (low32 w))).negative = true
    have h := narrow_spec (low32 w)
    generalize fields (narrow (low32 w)) = out at h ⊢
    cases h with
    | finite _ _ | infinity _ _ => exact neg
    | nan e f => exact False.elim (special ⟨e,f⟩)
  have high : narrowWord w < 2^16 := BitVec.isLt _
  have top : narrowWord w / 2^15 = 1 := by omega
  rw [← Nat.mod_add_div (narrowWord w ||| 0x8000) (2^15), Nat.or_mod_two_pow, Nat.or_div_two_pow]
  simp [top]
  omega

/-- Widen BF16 with a single quiet NaN and signed zero for exponent zero. -/
def widenFlush (x : Raw) : Single :=
  if nan x then Vive.IEEE.quietNaN .binary32
  else if (fields x).exponent = 0 then
    if (fields x).negative then 0x80000000 else 0
  else widen x

def wideFlushWord (w : UInt64) := (widenFlush (low16 w)).toNat

open Vive.Compiler.Correspondence.Lexical (Term)
open Vive.Compiler.Correspondence.Conversion.BFloat16 (lift chooseNaN)

def wideningFlush : Schema :=
  let raw := lift (.input 0)
  let mag := Term.bin .band raw (.lit 0x7fffffff)
  let sign := Term.bin .band raw (.lit 0x80000000)
  let clean := Term.choose (.ofCmp .lt mag (.lit 0x800000)) sign raw
  ⟨.word, .word, .accept (.word (chooseNaN 0x7fffffff 0x7f800000 0x7fc00000 raw clean))⟩

theorem widen_flush_law : WordLaw wideningFlush wideFlushWord := by
  refine ⟨rfl, rfl, fun w => ⟨_, rfl, ?_⟩⟩
  let raw := (w &&& 0xffff) <<< 16
  have bits : raw.toNat = (widen (low16 w)).toNat :=
    lift_eval (env := fun _ => w) (.input 0)
  have mag : (raw &&& 0x7fffffff).toNat = (w.toNat % 2^15) * 2^16 := by
    rw [UInt64.toNat_and, bits, widen_pattern]
    change (w.toNat % 2^16 * 2^16) &&& (2^31 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have special : 0x7f800000 < (raw &&& 0x7fffffff).toNat ↔ nan (low16 w) := by
    rw [mag, ← nan16_test]
    omega
  have small : (raw &&& 0x7fffffff).toNat < 0x800000 ↔ (fields (low16 w)).exponent = 0 := by
    rw [mag]
    change _ ↔ w.toNat % 2^16 / 128 % 256 = 0
    omega
  change (if 0x7f800000 < (raw &&& 0x7fffffff).toNat then 0x7fc00000
    else if (raw &&& 0x7fffffff).toNat < 0x800000 then raw &&& 0x80000000 else raw).toNat = _
  simp only [special, small, wideFlushWord, widenFlush]
  split
  · rfl
  · split
    · rw [UInt64.toNat_and, bits, widen_pattern]
      change (w.toNat % 2^16 * 2^16) &&& ((2^1-1) * 2^31) =
        (if decide (2^15 ≤ w.toNat % 2^16) then (0x80000000 : BitVec 32) else 0).toNat
      rw [field_mask]
      split <;> simp_all <;> omega
    · exact bits

end ViveProofs.Arithmetic.BFloat16
