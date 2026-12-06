-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Mode.Actual

/-! Arithmetic inheritance from an authored line or a generated
    sequence. The most recent change takes precedence. -/
namespace ViveProofs.Parser.Family
open Vive.Source (ArithmeticMode)
open Vive.Surface.Frame (arithmeticMode?)

namespace Mode

def Change (select : ArithmeticMode → Prop) (before_ after_ : ArithmeticMode) :=
  select after_ ∨ ((∀ m, ¬select m) ∧ before_ = after_)

theorem change_iff (h : ∀ m, value = some m ↔ select m) : value.getD a = b ↔ Change select a b := by
  simp only [Change,←h]
  cases value <;> simp

theorem change_row : (arithmeticMode? row.toSubstring).getD a = b ↔ Change (Selects row) a b := change_iff (fun _ => selects_iff row)

theorem change_table (source : Block path lines start b) :
    b.arithmetic?.getD a = next_ ↔ Change (LastGenerated path b) a next_ := change_iff (fun _ => actual_iff source)

end Mode

end ViveProofs.Parser.Family
