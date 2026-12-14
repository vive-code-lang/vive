-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan

namespace Vive.C

/-- Copy the plain prefix in one span. Escape question marks too, so
    C11 trigraphs cannot rewrite the literal. -/
def quoted (text : String) : String :=
  let first : String.Pos := ⟨Text.scan text fun c => (escape? c).isNone⟩
  let body :=
    if first == text.endPos then "\"" ++ text
    else
      let start := if first == 0 then "\"" else "\"" ++ text.extract 0 first
      Substring.foldl append start ⟨text, first, text.endPos⟩
  body.push '"'
where
  @[inline] escape? (c : Char) : Option String := match c with
    | '\\' => some "\\\\"
    | '"' => some "\\\""
    | '?' => some "\\?"
    | '\r' => some "\\r"
    | '\n' => some "\\n"
    | _ => none
  append (out : String) (c : Char) := match escape? c with
    | some pair => out ++ pair
    | none => out.push c

end Vive.C
