-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan

namespace Vive.Text

/-- Reuse the input string when the output prefix is empty. -/
@[inline] def appendPlain (out text : String) := if out.isEmpty then text else out ++ text

/-- Copy a plain prefix in one span and fold over only the remaining scalars. -/
@[inline] def appendEscaped (plain : Char → Bool) (append : String → Char → String) (out text : String) : String :=
  if text.isEmpty then out else
  let first : String.Pos := ⟨scan text plain⟩
  if first == 0 then text.foldl append out
  else if first == text.endPos then appendPlain out text
  else Substring.foldl append (appendPlain out (text.extract 0 first)) ⟨text,first,text.endPos⟩

/-- Of the characters above `"`, JSON requires escaping only backslash. -/
@[inline] def needsJsonEscape (b : Char) :=
  if b > '"' then b == '\\' else b < ' ' || b == '"'

/-- Escape pairs shared by C and JSON string literals. -/
@[inline] def quotePair? : Char → Option String
  | '\\' => some "\\\\"
  | '"' => some "\\\""
  | '\r' => some "\\r"
  | '\n' => some "\\n"
  | _ => none

end Vive.Text
