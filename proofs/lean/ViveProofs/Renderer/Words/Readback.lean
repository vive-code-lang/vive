-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Readback.Binary
import ViveProofs.Renderer.Operands
import ViveProofs.Renderer.Words.Algebra

/-! The scalar word emitter on arbitrary literals and physical slots.
    Expression readback needs only a syntactically valid helper prefix. -/
namespace ViveProofs.Renderer.Words.Readback
open Vive.Core Native
open Vive.C.Scalar (Expr Number Lookup)
open Vive.C.Scalar.Parser (parseExpr)
open ScalarC (homes)
open ScalarC.Workers (Formula wordBinary)
open Operands (Phrase)
variable {e : Emitter} {a b : Arg} {env : Lookup}

theorem operands (prefix_ : Prefix n) (op : Bin) (e : Emitter) (a b : Arg) :
    ∃ x y, (homes e).arg a = some x ∧ (homes e).arg b = some y ∧
      Phrase (precedence op) (Instructions.binExpr n op (e.arg a) (e.arg b)) (wordBinary op x y) := by
  obtain ⟨_,x,toX,readX⟩ := Operands.arg_present e a
  obtain ⟨_,y,toY,readY⟩ := Operands.arg_present e b
  exact ⟨x,y,readX,readY,binary toX.simple toY.simple prefix_ op⟩

theorem parses (prefix_ : Prefix n) (op : Bin) (e : Emitter) (a b : Arg) :
    parseExpr (Instructions.binExpr n op (e.arg a) (e.arg b)) =
      Formula.targetAt (homes e) (.binary op a b) := by
  obtain ⟨x,y,x_,y_,text⟩ := operands prefix_ op e a b
  rw [text.complete (positive op)]
  simp [Formula.targetAt,x_,y_]

def evaluate (env : Lookup) (text : String) : Option Number :=
  (parseExpr text).bind (·.eval env)

theorem evaluates (prefix_ : Prefix n) (op : Bin) (x y : UInt64)
    (a_ : evaluate env (e.arg a) = some ⟨.u64,x.toNat⟩)
    (b_ : evaluate env (e.arg b) = some ⟨.u64,y.toNat⟩) :
    ∃ t, evaluate env (Instructions.binExpr n op (e.arg a) (e.arg b)) = some ⟨t,(op.eval x y).toNat⟩ := by
  obtain ⟨_,_,x_,y_,text⟩ := operands prefix_ op e a b
  simp only [evaluate,Operands.parsed_arg,x_,y_,Option.some_bind] at a_ b_
  unfold evaluate
  rw [text.complete (positive op)]
  exact binary_exact op a_ b_

end ViveProofs.Renderer.Words.Readback
