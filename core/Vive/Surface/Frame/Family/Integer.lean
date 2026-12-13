-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

namespace Vive.Surface.Frame

def StaticWord.integer? (name : String) : Option Core.IntRep :=
  if name == "word" then some ⟨false,.u64⟩ else Core.IntRep.ofName? name

/-- A typed integer occupies one row cell until expression parsing.
    Its parenthesized spelling also survives a round trip through source. -/
def integerCell? (s : String) : Option Int := do
  if s.front == '-' then return ← s.toInt?
  guard (s.front == '(' && s.back == ')')
  let content := (s.drop 1).dropRight 1
  if content.front == '-' then return ← content.toInt?
  let [ty,digits] := content.splitOn "(" | none
  let rep ← StaticWord.integer? ty
  guard (digits.back == ')')
  let value ← (digits.dropRight 1).toInt?
  guard (rep.lower ≤ value && value ≤ rep.upper)
  return value

end Vive.Surface.Frame
