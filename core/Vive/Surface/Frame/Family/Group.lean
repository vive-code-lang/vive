-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented

namespace Vive.Surface.Frame.FamilyBody

/-- The first row after a grouped header or invocation. -/
@[specialize lists] def groupEnd (lines : Array String) (i : Nat) (depth := 0) (lists := false) : Nat :=
  if h : i < lines.size then
    let next := Source.Rows.nesting lines[i].toSubstring depth lists
    if next == 0 then i+1 else groupEnd lines (i+1) next lists
  else i
termination_by lines.size - i

@[specialize lists] def group (lines : Array String) (i : Nat) (lists := false) : Nat × String :=
  let stop := groupEnd lines i 0 lists
  let text := if stop == i+1 then lines[i]! else String.intercalate "\n" (lines.extract i stop).toList
  (stop,text)

private theorem end_bounds (lines : Array String) (i d : Nat) (lists : Bool) (live : i < lines.size) :
    i < groupEnd lines i d lists ∧ groupEnd lines i d lists ≤ lines.size := by
  rw [groupEnd,dif_pos live]
  dsimp only
  split
  · omega
  by_cases more : i+1 < lines.size
  · have := end_bounds lines (i+1) (Source.Rows.nesting lines[i].toSubstring d lists) lists more
    omega
  · rw [groupEnd,dif_neg more]; omega
termination_by lines.size - i

theorem group_bounds (live : i < lines.size) (lists := false) :
    i < (group lines i lists).1 ∧ (group lines i lists).1 ≤ lines.size :=
  end_bounds lines i 0 lists live

end Vive.Surface.Frame.FamilyBody
