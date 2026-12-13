-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented

namespace Vive.Surface.Frame.FamilyBody

/-- The first row after a parenthesized template header or invocation. -/
def groupEnd (lines : Array String) (i : Nat) (depth := 0) : Nat :=
  if h : i < lines.size then
    let next := Source.Rows.nesting lines[i].toSubstring depth
    if next == 0 then i+1 else groupEnd lines (i+1) next
  else i
termination_by lines.size - i

def group (lines : Array String) (i : Nat) : Nat × String :=
  let stop := groupEnd lines i
  let text := if stop == i+1 then lines[i]! else String.intercalate "\n" (lines.extract i stop).toList
  (stop,text)

private theorem end_bounds (lines : Array String) (i d : Nat) (live : i < lines.size) :
    i < groupEnd lines i d ∧ groupEnd lines i d ≤ lines.size := by
  rw [groupEnd,dif_pos live]
  dsimp only
  split
  · omega
  by_cases more : i+1 < lines.size
  · have := end_bounds lines (i+1) (Source.Rows.nesting lines[i].toSubstring d) more
    omega
  · rw [groupEnd,dif_neg more]; omega
termination_by lines.size - i

theorem group_bounds (live : i < lines.size) : i < (group lines i).1 ∧ (group lines i).1 ≤ lines.size :=
  end_bounds lines i 0 live

end Vive.Surface.Frame.FamilyBody
