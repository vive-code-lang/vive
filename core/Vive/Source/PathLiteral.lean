-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer

namespace Vive.Source.PathLiteral

/-- Line imports and brace directives use the same quoted string syntax. -/
def quoted (raw : String) : Except String String :=
  (Lean.Json.parse raw).bind Lean.Json.getStr?

def fileName (name : String) : String :=
  if name.endsWith ".vive" then name else name ++ ".vive"

def operand (group : Bool) (word : String) : Except String String := do
  unless word.startsWith "\"" do return word
  let name ← (quoted word).mapError fun _ => "expected a quoted import path"
  return if group && !name.isEmpty then fileName name else name

/-- Decode only file-name positions. The qualifier remains an identifier. -/
def read : List String → Except String (List String)
  | "pub" :: rest => ("pub" :: ·) <$> read rest
  | "import" :: name :: tail => (fun p => "import" :: p :: tail) <$> operand false name
  | "imports" :: names => ("imports" :: ·) <$> names.mapM (operand true)
  | "providers" :: names => ("providers" :: ·) <$> names.mapM (operand true)
  | words => pure words

/-- Keep simple paths short. Escape characters that the line reader interprets. -/
def render (name : String) : String :=
  if name.any fun c => c.isWhitespace || "#()\"\\<>".contains c then
    (Lean.Json.str name).compress
  else name

end Vive.Source.PathLiteral
