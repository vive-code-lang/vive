-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.WordFacts

/-! Constant folding depends only on the values of the two operands.
These laws apply to the scheduler and to the ordinary Reference frame. -/

namespace Vive.Analysis.WordFacts
open Vive.Core.IR
variable {read : Arg → Option UInt64} (literal : ∀ n, read (.lit n) = some n)
include literal

theorem folded_word {op : Bin} (ha : read a = some av) (hb : read b = some bv)
    (folded : foldBin op a b = some out) : read out = some (op.eval av bv) := by
  cases a <;> cases b <;> cases op <;>
    simp only [foldBin, literal, Option.some.injEq] at folded ha hb <;>
    (repeat' split at folded) <;> simp_all [Bin.eval] <;> subst out <;> simp_all

theorem folded_branch {cmp : Cmp} (ha : read a = some av) (hb : read b = some bv)
    (folded : foldCmp cmp a b = some out) : cmp.eval av bv = out := by
  cases a <;> cases b <;> cases cmp <;>
    simp only [foldCmp, literal, Option.some.injEq] at folded ha hb <;>
    (repeat' split at folded) <;> simp_all [Cmp.eval, UInt64.lt_irrefl, UInt64.le_refl]

end Vive.Analysis.WordFacts
