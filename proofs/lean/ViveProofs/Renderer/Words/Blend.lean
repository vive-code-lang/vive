-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Formula
import Vive.Core.LiteralBranchBounds

/-! Selecting two literal words with unsigned subtraction and a mask.
The comparison supplies 0 or 1. Unsigned subtraction from zero supplies
the mask, and xor toggles exactly the bits that differ. -/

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

theorem blend_eval_of (operands : OperandValues homes get slots f)
    (expr : f.blendAt homes = some e) (found : value slots f = .ok result) : WordVal get e result := by
  unfold Formula.blendAt at expr
  split at expr <;> try contradiction
  obtain ⟨_,lx,rest⟩ := Option.bind_eq_some.mp expr
  obtain ⟨_,ry,done⟩ := Option.bind_eq_some.mp rest
  cases Option.some.inj done
  obtain ⟨_,left,more⟩ := Result.bind_ok found
  obtain ⟨_,right,ret⟩ := Result.bind_ok more
  cases ret
  exact blend_eval (operands _ (.head _) lx left) (operands _ (.tail _ (.head _)) ry right)

end ViveProofs.Renderer.Words
