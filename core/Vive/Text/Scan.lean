-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Text

/-- Read one scalar at a UTF-8 boundary. -/
@[inline] def scalarAt (s : String) (i : Nat) : Char :=
  if h : s.atEnd ⟨i⟩ then s.get ⟨i⟩ else s.get' ⟨i⟩ h

/-- Byte offset at the end of the maximal prefix accepted by `p`. -/
@[specialize] def scan (s : String) (p : Char → Bool) (i : Nat := 0) : Nat :=
  if h : s.atEnd ⟨i⟩ then i
  else if p (s.get' ⟨i⟩ h) then scan s p (s.next' ⟨i⟩ h).byteIdx else i
termination_by s.utf8ByteSize - i
decreasing_by exact Nat.sub_lt_sub_left (Nat.gt_of_not_le (mt decide_eq_true h)) (String.lt_next s ⟨i⟩)

/-- The prefix preceding the first delimiter, or the entire spelling. -/
@[inline] def before (s : String) (delimiter : Char) : String :=
  s.extract 0 ⟨scan s (· != delimiter)⟩

end Vive.Text
