-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer
import Vive.IEEE.Decimal

namespace Vive.Surface

/-- Scan the unsigned magnitude once. A table can read a ratio from the
    same tokens when they do not form one decimal. -/
@[inline] def decimalOr? (p : IEEE.Precision) (raw : String)
    (other : Bool → String → Array Token → Option (IEEE.Raw p)) : Option (IEEE.Raw p) := do
  let negative := raw.front == '-'
  let magnitude := if negative then raw.drop 1 else raw
  let .ok tokens := lex "" magnitude 1 | none
  let #[t,_] := tokens | other negative magnitude tokens
  guard (t.text == magnitude && t.isBase10)
  let bits := IEEE.ofDecimal p magnitude
  return if negative then IEEE.negate p bits else bits

def decimalBits? (p : IEEE.Precision) (raw : String) :=
  decimalOr? p raw fun _ _ _ => none

end Vive.Surface
