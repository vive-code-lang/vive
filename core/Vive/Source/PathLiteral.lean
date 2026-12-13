-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode

namespace Vive.Source.PathLiteral

/-- A path uses the same Unicode scalars and escapes as a text operand. -/
def quoted (raw : String) : Except String String :=
  if raw.front == '"' then
    (Core.ByteLiterals.decode raw).map fun bytes => String.fromUTF8! ⟨bytes⟩
  else .error "expected a quoted path"

def fileName (name : String) : String :=
  if name.endsWith ".vive" then name else name ++ ".vive"

def render (name : String) : String :=
  if name.endsWith ".vive" then (name.foldl escape "\"").push '"'
  else name
where
  escape (out : String) : Char → String
    | '"' => out ++ "\\\"" | '\\' => out ++ "\\\\"
    | '\n' => out ++ "\\n" | '\r' => out ++ "\\r" | '\t' => out ++ "\\t"
    | c => out.push c

end Vive.Source.PathLiteral
