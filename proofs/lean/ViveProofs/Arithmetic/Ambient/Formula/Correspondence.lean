-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Formula.Effects

/-!
# Exact meaning of the hexadecimal sign normalization

A negative finite encoding becomes unary minus applied to the
positive encoding. The transformation toggles the sign twice
when the expression is evaluated, preserving the exact bits,
including negative zero. It adds no environment query. Every
subterm keeps its meaning, including the factor computations
available at contracting arithmetic nodes.
-/

namespace ViveProofs.Arithmetic.Ambient.Formula

open Vive.IEEE Vive.IEEE.Ambient Vive.IEEE.Ambient.Formula

private theorem negate_twice (p : Precision) (x : Raw p) : negate p (negate p x) = x := by
  simp [negate, BitVec.xor_assoc]

theorem literal_meaning (ctx : Context σ) (p : Precision) (v : UInt64) :
    meaning ctx p (literal p v) = meaning ctx p (.bits v) := by
  unfold literal
  split
  · simp only [meaning, negative, plain, bits_word, negative_value, negate_twice]
    rfl
  · rfl

theorem normalized_meaning (ctx : Context σ) (p : Precision) (expr : Expression) :
    meaning ctx p (normalized p expr) = meaning ctx p expr := by
  induction expr <;> simp_all only [normalized,meaning,literal_meaning]

theorem normalized_row (ctx : Context σ) (p : Precision) (expressions : List Expression)
    (results : List FormulaResult) :
    row ctx p (expressions.map (normalized p)) results = row ctx p expressions results := by
  induction expressions generalizing results with
  | nil => rfl
  | cons e es ih =>
    cases results <;> simp only [row, List.map_cons, normalized_meaning, ih]

theorem normalized_perform (host : Host σ) (prog : Program) (args : Option (List Input)) :
    perform host prog.normal args = perform host prog args := by
  cases args <;> simp only [perform, Program.normal, normalized_row]

theorem normalized_exec (host : Host σ) (prog : Program) :
    prog.normal.Exec host xs before out after ↔ prog.Exec host xs before out after := by
  simp only [Program.Exec, normalized_perform]
  rfl

end ViveProofs.Arithmetic.Ambient.Formula
