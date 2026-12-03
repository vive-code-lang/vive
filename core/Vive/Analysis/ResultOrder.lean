-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Flat order for partial compiler passes. The logical least result is
    an error, so a successful result can be unfolded through the defining
    equation. The executable implementation retains ordinary recursion. -/
namespace Vive.Analysis.ResultOrder

open Lean.Order

scoped instance : PartialOrder (Except String α) := inferInstanceAs (PartialOrder (FlatOrder (.error "" : Except String α)))
noncomputable scoped instance : CCPO (Except String α) := inferInstanceAs (CCPO (FlatOrder (.error "" : Except String α)))
scoped instance : MonoBind (Except String) where
  bind_mono_left h := by cases h <;> constructor
  bind_mono_right h := by
    rename_i v _ _
    cases v <;> first | exact .refl | exact h _

end Vive.Analysis.ResultOrder
