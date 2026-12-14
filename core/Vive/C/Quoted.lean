-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Escape

namespace Vive.C

/-- Escape question marks too, so C11 trigraphs cannot rewrite the literal. -/
def quoted (text : String) :=
  (Text.appendEscaped (fun c => (escape? c).isNone) append "\"" text).push '"'
where
  @[inline] escape? (c : Char) := match c with
    | '?' => some "\\?"
    | _ => Text.quotePair? c
  append (out : String) (c : Char) := match escape? c with
    | some pair => out ++ pair
    | none => out.push c

end Vive.C
