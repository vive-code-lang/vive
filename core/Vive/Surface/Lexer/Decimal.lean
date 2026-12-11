-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer
import Vive.IEEE.Decimal

namespace Vive.Surface

/-- Lex a complete signed decimal and round it once at the declared precision. -/
def decimalBits? (p : IEEE.Precision) (raw : String) : Option (IEEE.Raw p) := do
  let negative := raw.startsWith "-"
  let magnitude := if negative then raw.drop 1 else raw
  let .ok #[t,_] := lexFrame "" magnitude 1 | none
  guard (t.text == magnitude && t.isBase10)
  let bits := IEEE.ofDecimal p magnitude
  return if negative then IEEE.negate p bits else bits

end Vive.Surface
