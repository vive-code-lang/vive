-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.C

/-- Escape question marks too, so C11 trigraphs cannot rewrite the literal. -/
def quoted (text : String) : String :=
  (text.foldl append "\"").push '"'
where
  append (out : String) (c : Char) : String :=
    match c with
    | '\\' | '"' | '?' => (out.push '\\').push c
    | '\r' => out ++ "\\r"
    | '\n' => out ++ "\\n"
    | _ => out.push c

end Vive.C
