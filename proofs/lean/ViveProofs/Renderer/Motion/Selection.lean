-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Operands

/-! Both alternatives are defined. The conditional expression and
    the eager word selection therefore compute the same value. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Words (number)
variable {read : Lookup} {t x y : Expr} {v w : UInt64} {b : Number}

theorem condition (ok : Comparison op) (left : x.eval read ops = some (number v)) (right : y.eval read ops = some (number w)) :
    ∃ b, (Expr.binary op x y).eval read ops = some b := by
  rw [Expr.eval,left,right]
  simp only [Comparison,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,rfl⟩

private theorem common : CType.u64.common .u64 = .u64 := rfl

theorem ternary (test : t.eval read ops = some b) (high : x.type read = some .u64) (low : y.type read = some .u64)
    (yes : x.eval read ops = some (number v)) (no : y.eval read ops = some (number w)) :
    (Expr.cond t x y).eval read ops = some (number (if b.val ≠ 0 then v else w)) := by
  rw [Expr.eval,test,high,low]
  by_cases choose : b.val = 0 <;> simp [choose,yes,no,common,converted,number,Workers.word_cast]

theorem eager (test : t.eval read = some b) (yes : x.eval read = some (number v)) (no : y.eval read = some (number w)) :
    (Expr.wordSelect t x y).eval read = some (number (if b.val ≠ 0 then v else w)) := by
  rw [Expr.eval,test,yes,no]
  change some (selectWord b (number v) (number w)) = _
  by_cases choose : b.val = 0 <;> simp [choose,selectWord,converted,number,Workers.word_cast]

end ViveProofs.Renderer.Motion
