-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Formula
import ViveProofs.Renderer.Product.Wide
import Vive.Core.LiteralBranchBounds

/-! Unsigned subtraction from zero turns a comparison into a mask.
Xor toggles just the bits that differ between two literal words.
A checked multiply can take the low word of a full product. -/

namespace ViveProofs.Renderer.Words
open Vive.Core Native Reference
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Workers (Formula blend)
variable {get : Lookup} {cmp : Cmp} {f : Formula} {result : UInt64}

private theorem literal (n : UInt64) : WordVal get (.literal .u64 n.toNat) n := eval_literal (word_range n)

private theorem castWord (test : Test get condition b) : WordVal get (.cast .u64 condition) (if b then 1 else 0) := by
  unfold WordVal Eval
  rw [Expr.eval,test]
  cases b <;> rfl

theorem blend_eval (x : WordVal get l a) (y : WordVal get r b) :
    WordVal get (blend cmp l r t n) (if cmp.eval a b then t else n) := by
  let test := ScalarC.Workers.compare cmp l r
  let flag : UInt64 := if cmp.eval a b then 1 else 0
  let mask := Expr.binary .sub (.literal .u64 0) (.cast .u64 test)
  let bits := Expr.binary .band mask (.literal .u64 (t ^^^ n).toNat)
  have yes : WordVal get (.cast .u64 test) flag := castWord (Words.cmp cmp x y)
  have all : WordVal get mask (0 - flag) := (eval_binary .sub (literal 0) yes).trans (sub 0 flag)
  have changed : WordVal get bits ((0 - flag) &&& (t ^^^ n)) :=
    (eval_binary .band all (literal _)).trans (band _ _)
  rw [←LiteralBranches.maskedValue_eq]
  exact (eval_binary .xor (literal n) changed).trans (xor _ _)

theorem expanded_eval_of (operands : OperandValues homes get slots f)
    (expr : f.expandedAt homes = some e) (found : value slots f = .ok result) : WordVal get e result := by
  unfold Formula.expandedAt at expr
  split at expr <;> try contradiction
  all_goals
    obtain ⟨_,lx,rest⟩ := Option.bind_eq_some.mp expr
    obtain ⟨_,ry,done⟩ := Option.bind_eq_some.mp rest
    cases Option.some.inj done
    obtain ⟨_,left,more⟩ := Result.bind_ok found
    obtain ⟨_,right,ret⟩ := Result.bind_ok more
    cases ret
    have l := operands _ (.head _) lx left
    have r := operands _ (.tail _ (.head _)) ry right
  · exact Product.low (Product.full l r)
  · exact blend_eval l r

end ViveProofs.Renderer.Words
