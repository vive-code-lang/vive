-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
import Vive.Surface.Lexer.ASCII
import Vive.Text.Scan

namespace Vive.Surface.Frame

def StaticWord.integer? (name : String) : Option Core.IntRep :=
  if name == "word" then some ⟨false,.u64⟩ else Core.IntRep.ofName? name

/-- A built-in integer literal is one operand even without outer parentheses.
    Keep nominal integers grouped so the reader can distinguish them from calls. -/
def integerSpelling (ty : Option String) (n : Int) : String :=
  let digits := toString n
  match ty with
  | some name =>
    let atom := name ++ "(" ++ digits ++ ")"
    if (StaticWord.integer? name).isSome then atom else "(" ++ atom ++ ")"
  | none => if n < 0 then "(" ++ digits ++ ")" else digits

/-- A sign or closing parenthesis distinguishes a supplied integer from
    plain digits. Inspect the window before copying its text. -/
@[inline] def integerCandidate (s : String) (start := 0) (stop := s.utf8ByteSize) :=
  start+1 < stop && (Lexer.byteAt s start == Lexer.ascii '-' ||
    Lexer.byteAt s (stop-1) == Lexer.ascii ')')

private def signedNumeral? (s : String) : Option Int := do
  let neg := s.front == '-'
  let n : Int ← number.value? (if neg then (s.drop 1).trimLeft else s)
  return if neg then -n else n

/-- Read a whole supplied literal or its parenthesized stored spelling. -/
private def integerText? (s : String) : Option (Option String × Int) := do
  guard (integerCandidate s)
  if s.front == '-' then return (none,← signedNumeral? s)
  let wrapped := s.front == '('
  let mut content := s.toSubstring
  if wrapped then
    for _ in [:s.utf8ByteSize] do
      content := ((content.drop 1).dropRight 1).trim
      if content.front != '(' then break
      guard (s.get (s.prev content.stopPos) == ')')
  if content.front.isDigit || content.front == '-' then return (none,← signedNumeral? content.toString)
  let ty := content.takeWhile (· != '(')
  let digits := {content with startPos := ty.stopPos}
  guard (digits.front == '(' && s.get (s.prev digits.stopPos) == ')')
  return (some ty.toString, ← signedNumeral? ((digits.drop 1).dropRight 1).trim.toString)

/-- Preserve the full spelling of a stored nominal integer. Declaration
    values and counts use only literals with a checked primitive width. -/
def integerCell? (s : String) (primitive := false) : Option (Option String × Int) :=
  match integerText? s with
  | value@(some (some name,n)) =>
    let valid := match StaticWord.integer? name with
      | some rep => (Core.IntDomain.full rep).contains n
      | none => !primitive && s == integerSpelling (some name) n
    if valid then value else none
  | value => value

/-- Raw array counts and catalog cells require a primitive integer. -/
@[inline] def primitiveCell? (s : String) := (integerCell? s true).map Prod.snd

end Vive.Surface.Frame
