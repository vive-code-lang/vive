-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Fields
import ViveProofs.Arithmetic.Conversion.Input
import ViveProofs.Arithmetic.Conversion.Path

/-!
# Exact value and refusal in the standard unsigned conversions

The extracted result tree computes the declared integer rounding of
the decoded binary64 input. Its status is successful exactly when
the mathematical result is present, and its published word stores
that natural number exactly. The interpreter needs at most the
selected worker's instruction count for any input encoding.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open FrameOccupancy.Composition (Inputs Shaped layout)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Floating (word_exact)
open Floating (unpack unpack_valid encode_unpack encoded_nat)
open Scaling (packed unsigned_eval natural)
open Vive.IEEE (decode)

abbrev unsignedResult (up : Bool) (bits : Raw .binary64) := Floating.Unsigned.result up (decode .binary64 bits)

abbrev argument (bits : Raw .binary64) := unary (.fp .binary64 bits)

theorem unsigned_expression (up : Bool) (bits : Raw .binary64) :
    (unsigned up).tree.eval (inputs (argument bits)) = (unsignedResult up bits).map packed := by
  have valid := unpack_valid .binary64 bits
  have exactBits : natural (inputs (argument bits)) (.input 0) = Floating.encoding .binary64 (unpack .binary64 bits) := by
    rw [natural, Term.eval, unary_float, word_exact, ← encoded_nat valid, encode_unpack]
  rw [unsigned_eval up exactBits valid, unsignedResult, Floating.Unsigned.decode_field]

theorem unsigned_result (spec : Implements q (unsigned up)) (bits : Raw .binary64) :
    ∃ ok final, Machine.exec p policy (extra+q.code.size) (Machine.frame q (argument bits)) [] m =
      .ok (.returned ok final, m) ∧ Publishes 1 ((unsignedResult up bits).map packed) ok final := by
  have supplied := supply spec.interface (rs := p.records) (value := .fp .binary64 bits) rfl .fp
  simpa only [unsigned_expression] using computes (extra := extra) (policy := policy) (m := m) spec.program supplied

private theorem map_iff (predicted : Option Nat) (actual : Option UInt64)
    (small : ∀ n, predicted = some n → n < 2^64) :
    predicted.map packed = actual.map Value.word ↔ predicted = actual.map UInt64.toNat := by
  cases predicted <;> cases actual <;> simp [packed]
  rename_i n v
  have bound := small n rfl
  rw [← UInt64.toNat_inj, show n.toUInt64.toNat = n % 2^64 from rfl, Nat.mod_eq_of_lt bound]

theorem unsigned_word (up : Bool) (bits : Raw .binary64) (actual : Option UInt64) :
    (unsignedResult up bits).map packed = actual.map Value.word ↔ unsignedResult up bits = actual.map UInt64.toNat :=
  map_iff _ actual (fun _ h => Floating.Unsigned.result_bound bits h)

end ViveProofs.Arithmetic.Conversion
