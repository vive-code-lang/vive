-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Text

/-- Read one scalar at a UTF-8 boundary. Identifier and type syntax consist
    mostly of ASCII, for which the leading byte is the scalar. -/
@[inline] def scalarAt (s : String) (i : Nat) : Char :=
  if h : i < s.utf8ByteSize then
    let byte := s.getUtf8Byte i h
    if byte < 128 then Char.ofUInt8 byte else s.get ⟨i⟩
  else s.get ⟨i⟩

/-- Byte offset at the end of the maximal prefix accepted by `p`. -/
@[specialize] def scan (s : String) (p : Char → Bool) (i : Nat := 0) : Nat :=
  if _h : i < s.utf8ByteSize then
    let c := scalarAt s i
    if p c then scan s p (i + inline c.utf8Size) else i
  else i
termination_by s.utf8ByteSize - i
decreasing_by exact Nat.sub_lt_sub_left _h (Nat.lt_add_of_pos_right (scalarAt s i).utf8Size_pos)

/-- The prefix preceding the first delimiter, or the entire spelling. -/
@[inline] def before (s : String) (delimiter : Char) : String :=
  s.extract 0 ⟨scan s (· != delimiter)⟩

end Vive.Text
