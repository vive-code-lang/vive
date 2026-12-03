-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Directive.Head

/-! The same directive rules apply to individual copied rows after
    comment masking or template substitution. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyDirective
open Text (Suffix window)

namespace Directive

private theorem all (row : String) : Suffix row 0 (row.toList ++ []) := by simpa using Suffix.start row

private theorem whole (row : String) : window row 0 row.toList = row.toSubstring := by
  unfold window String.toSubstring; rw [Nat.zero_add]; rfl

theorem starts_row (row : String) : starts row.toSubstring tag ↔ Starts row.toList tag := by
  rw [←whole,starts_iff (all row)]

theorem selection_row (row : String) : selection row.toSubstring ↔ Selection row.toList [] := by
  rw [←whole,selection_iff (all row)]

theorem invokes_row (row : String) : invokes row.toSubstring ↔ Invocation row.toList := by
  rw [←whole,invokes_iff (all row)]

def Defines (row : String) := Starts row.toList "family" ∨ Starts row.toList "fragment"

theorem defines_row (row : String) : defines row.toSubstring ↔ Defines row := by
  simp only [defines,Bool.or_eq_true,starts_row,Defines]

end Directive

end ViveProofs.Parser.Family
