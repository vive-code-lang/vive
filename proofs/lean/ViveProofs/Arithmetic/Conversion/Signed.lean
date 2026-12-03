-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Input
import ViveProofs.Arithmetic.Conversion.Path
import ViveProofs.Arithmetic.Floating.Signed

/-!
# VC-007 · The standard signed integer to IEEE conversion

The source tree branches on the sign bit, subtracts from zero
modulo 2⁶⁴ when negative, converts the magnitude, and applies the
original sign. This is the algorithm whose mathematical result is
characterized by `IntegerBits`. `signed_result` gives this result
for every input of a selected worker satisfying the schema.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open FrameOccupancy.Composition (Inputs Shaped layout)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Floating (word_exact)
open Floating (IntegerBits signedConvert signedConvert_spec signedConvert_iff)
open Vive.Compiler.Correspondence.SignedWord (integer)

theorem signed_expression (p : Precision) (v : Vive.Compiler.Correspondence.Lexical.Inputs) :
    (signed p).tree.eval v = some (.fp p (signedConvert p (v 0))) := by
  simp only [signed, Tree.eval, Test.holds_cmp, Term.eval, IR.Cmp.eval, decide_eq_true_eq, signedConvert]
  split <;> rfl

theorem signed_result (spec : Implements q (signed precision)) (x : UInt64) :
    ∃ final, Machine.exec p policy (extra+q.code.size) (Machine.frame q (unary (.word x))) [] m =
      .ok (.returned true final, m) ∧ final[1]! = some (.fp precision (signedConvert precision x)) := by
  have supplied := supply spec.interface (rs := p.records) (value := .word x) rfl .word
  obtain ⟨ok, final, ran, written⟩ := computes (extra := extra) (policy := policy) (m := m) spec.program supplied
  rw [signed_expression, unary_word] at written
  have success : ok = true := written.1
  exact ⟨final, success ▸ ran, written.2 success⟩

end ViveProofs.Arithmetic.Conversion
