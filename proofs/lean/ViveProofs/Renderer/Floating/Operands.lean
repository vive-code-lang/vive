-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Block
import ViveProofs.Renderer.Expressions
import ViveProofs.Arithmetic.Floating.Instruction

/-!
# C carriers, raw loads and bit-only operations

Each live word operand has its unsigned value in the selected C
expression. Each live float operand has its raw bits in the unsigned
integer object of matching width. The representation fits that
object, including its sign bit and NaN payload.

The binary32 guard uses the usual C integer conversions. The sign
change uses a 64-bit XOR, even when the destination is 32 bits.
Its exact result still fits the original carrier.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core Native
open Vive.IEEE (Precision Raw)
open Vive.C.Scalar
open Vive.C.Floating (uint32 carrier readBits redirect)
open Arithmetic.Floating (Instruction signWeight word_exact)
open Native.ScalarC (Homes)
open Native.FloatingC (load signMask overflow)

variable {get : Lookup} {w : UInt64} {bits : Raw p}

/-- The C object type and stored unsigned representation. -/
def representation : Reference.Value → Option Number
  | .word n => some ⟨.u64, n.toNat⟩
  | .octet b => some ⟨.fixed IntDomain.octet.rep, b.toNat⟩
  | .fp p bits => some ⟨carrier p, bits.toNat⟩
  | _ => none

def wordAt (h : Homes) (get : Lookup) (arg : Arg) (w : UInt64) :=
  ∃ e, h.arg arg = some e ∧ Eval get e .u64 w.toNat

def integerAt (h : Homes) (get : Lookup) (arg : Arg) (w : UInt64) :=
  ∃ e ty v, FloatingC.integerArg h arg = some e ∧ Eval get e ty v ∧ intWord v = w

def rawAt (h : Homes) (get : Lookup) (p : Precision) (i : Nat) (bits : Raw p) :=
  ∃ e, load h i = some e ∧ Eval get e (carrier p) bits.toNat

abbrev Inputs (h : Homes) (get : Lookup) := Instruction (wordAt h get) (integerAt h get) (rawAt h get)

theorem fits_carrier (p : Precision) {n : Nat} (lt : n < 2 ^ p.width) : (carrier p).Fits (n : Int) := by
  cases p <;> exact unsigned_fits _ rfl lt

theorem representation_fits (h : representation v = some n) : n.ty.Fits n.val := by
  cases v <;> try contradiction
  case word w => cases h; exact fits_carrier .binary64 w.toNat_lt
  case octet b => cases h; exact unsigned_fits _ rfl b.toNat_lt
  case fp p bits => cases h; exact fits_carrier p bits.isLt

theorem read_bits (eval : Eval get e (carrier p) bits.toNat) : readBits get p e = some bits := by
  rw [readBits, eval]
  simp

private theorem guard_result (w : UInt64) :
    binary .le ⟨.u64, w.toNat⟩ ⟨uint32, 4294967295⟩ = some (truth (w.toNat < 2 ^ 32)) := by
  have fits : CType.u64.Fits w.toNat := fits_carrier .binary64 w.toNat_lt
  change some (truth (CType.u64.convert w.toNat ≤ 4294967295)) = _
  rw [convert_id fits]
  have eq : ((w.toNat : Int) ≤ 4294967295) ↔ w.toNat < 2 ^ 32 := by omega
  simp only [eq]

theorem import_fits (arg : Homes.arg h i = some e) (read : Eval get e .u64 w.toNat)
    (total : ¬ScalarInstr.canTakeFailure (.fromBits p i)) : w.toNat < 2 ^ p.width := by
  cases p with
  | binary64 => exact w.toNat_lt
  | binary32 =>
    cases i with
    | reg _ => contradiction
    | lit n =>
      cases Option.some.inj arg
      have lit := eval_literal (get := get) (fits_carrier .binary64 n.toNat_lt)
      have same : n.toNat = w.toNat := congrArg (·.val.toNat) (Option.some.inj (lit.symm.trans read))
      simpa [ScalarInstr.canTakeFailure, same, Precision.width] using total

theorem redirect_import (eval : Eval get e .u64 w.toNat) :
    redirect get (some (overflow e, no)) = some (if w.toNat < 2 ^ 32 then none else some no) := by
  have limit : Eval get (.cast uint32 (.literal .i64 4294967295)) uint32 4294967295 := rfl
  have cmp := (eval_binary .le eval limit).trans (guard_result w)
  unfold redirect overflow
  dsimp only
  rw [Expr.eval, cmp]
  by_cases legal : w.toNat < 2 ^ 32 <;> simp [legal, unary, truth]

private theorem fits_wide {n : Nat} (h : n < 2 ^ 64) : CType.u64.Fits (n : Int) := fits_carrier .binary64 h

private theorem wide {p : Precision} (x : Raw p) : x.toNat < 2 ^ 64 := by
  rw [← word_exact p x]
  exact UInt64.toNat_lt _

private theorem sign_small (p : Precision) : signWeight p < 2 ^ p.width := by cases p <;> decide

private theorem sign_wide (p : Precision) : signWeight p < 2 ^ 64 := by cases p <;> decide

private theorem raw_xor (p : Precision) (x : Raw p) :
    (Vive.IEEE.negate p x).toNat = x.toNat ^^^ signWeight p := by
  rw [Vive.IEEE.negate, BitVec.toNat_xor, BitVec.toNat_ofNat]
  change x.toNat ^^^ (signWeight p % 2 ^ p.width) = _
  rw [Nat.mod_eq_of_lt (sign_small p)]

private theorem xor_result (p : Precision) (x : Raw p) :
    binary .xor ⟨carrier p, x.toNat⟩ ⟨.u64, signWeight p⟩ = some ⟨.u64, (Vive.IEEE.negate p x).toNat⟩ := by
  have ty : (carrier p).common .u64 = .u64 := by cases p <;> decide
  have hx := wide x
  have hm := sign_wide p
  simp only [binary, ty, convert_id (fits_wide hx), convert_id (fits_wide hm), pattern_of_lt .u64 hx, pattern_of_lt .u64 hm,
    ← raw_xor, converted, convert_id (fits_wide (wide (Vive.IEEE.negate p x)))]

theorem eval_sign (eval : Eval get e (carrier p) bits.toNat) :
    Eval get (.binary .xor e (signMask p)) .u64 (Vive.IEEE.negate p bits).toNat := by
  have mask : Eval get (signMask p) .u64 (signWeight p) := by
    cases p <;> rfl
  exact (eval_binary .xor eval mask).trans (xor_result p bits)

end ViveProofs.Renderer.Floating
