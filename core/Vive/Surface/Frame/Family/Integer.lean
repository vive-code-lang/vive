-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

namespace Vive.Surface.Frame

def StaticWord.integer? (name : String) : Option Core.IntRep :=
  if name == "word" then some ⟨false,.u64⟩ else Core.IntRep.ofName? name

def integerSpelling (ty : Option String) (n : Int) : String :=
  let digits := toString n
  match ty with
  | some name => "(" ++ name ++ "(" ++ digits ++ "))"
  | none => if n < 0 then "(" ++ digits ++ ")" else digits

/-- A typed integer occupies one row cell until expression parsing.
    The type can be a file-qualified declaration identity. -/
def integerCell? (s : String) : Option (Option String × Int) := do
  if s.front == '-' then return (none,← s.toInt?)
  guard (s.front == '(' && s.back == ')')
  let content := s.toSubstring.drop 1 |>.dropRight 1
  if content.front == '-' then return (none,← content.toString.toInt?)
  let ty := content.takeWhile (· != '(')
  let digits := {content with startPos := ty.stopPos}
  guard (digits.front == '(' && s.get (s.prev digits.stopPos) == ')')
  return (some ty.toString,← ((digits.drop 1).dropRight 1).toString.toInt?)

/-- Type notation can contain a raw spelling that was never evaluated
    as a row. Resolve the primitive and its bounds before using a count. -/
def dimensionCell? (s : String) : Option Int := do
  let (name,value) ← integerCell? s
  if let some ty := name then
    let rep ← StaticWord.integer? ty
    guard (rep.lower ≤ value && value ≤ rep.upper)
  return value

end Vive.Surface.Frame
