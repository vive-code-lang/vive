-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Mode.Directive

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

end Mode

end ViveProofs.Parser.Family
