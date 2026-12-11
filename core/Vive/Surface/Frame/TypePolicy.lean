-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Lexer
import Vive.Surface.Frame.TypeNames

/-! Parse the type and arithmetic policy in a file-local defaults row.
    The lexical family pass and the header and body readers share this parser. -/
namespace Vive.Surface.Frame

export Source (ArithmeticMode)

def PlaceTypes.lookup (p : PlaceTypes) (name : String) := p.named[name]? <|> p.defaultType

namespace Logical

def typeWord (stop : List String) : Parse String :=
  TypeNames.expandNotation <$> parseWord stop

/-- Locate the initializer of a typed local before expanding a fragment
    or reading a procedure body. A line ending in a colon is a label. -/
def typedInitializer? (ts : Array Token) (name : Nat) : Option Nat := do
  let colon ← ts[name+1]?
  guard (colon.text == ":" && (← ts[name+2]?).line == colon.line)
  let .ok _ c := parseWord [":=",",","=",":",";","{","}"] {path := "", tokens := ts, pos := name+2}
    | none
  guard ((← ts[c.pos]?).text == ":=")
  return c.pos

def arithmeticPolicy : Parse Source.ArithmeticMode := do
  let token ← Surface.take
  let ambient ← Surface.accept "ambient"
  let some mode := Source.ArithmeticMode.read? token.text ambient
    | Surface.syntaxError token "expected checked or wrapping in defaults"
  return mode

def policySuffix : Parse Source.ArithmeticMode := do
  let mode ← arithmeticPolicy
  Surface.expect "<eof>"
  return mode

/-- Reserve a trailing mode when counting optional family operands. -/
def policyWidth (tokens : Array Token) :=
  let width := if tokens[tokens.size-2]?.any (·.text == "ambient") then 2 else 1
  let start := tokens.size-1-width
  if tokens[start]?.any (fun t =>
      tokens[start-1]?.any (fun prev => t.column > prev.endColumn) &&
      (Source.ArithmeticMode.read? t.text (width == 2)).isSome)
    then width else 0

def typePolicy : Parse (String × Source.ArithmeticMode) := do
  Surface.expect "defaults"
  let ty ← typeWord ["checked", "wrapping"]
  return (ty, ← policySuffix)

def readTypePolicy (path : String) (line : Nat) (text : String) : Except String (String × Source.ArithmeticMode) := do
  return (← Pass.finish typePolicy {path,tokens := ← lexFrame path text line}).1

/-- A family can have operands named `checked` and `wrapping`. During
    definition collection their arity is still unknown, so read its mode from the end. -/
def defaultsPolicy (text : String) : Except String Source.ArithmeticMode := do
  let tokens ← lexFrame "<source>" text 1
  let s : Cursor := {path := "<source>",tokens}
  if tokens[1]?.any (·.text == "..") then
    return (← Pass.finish policySuffix {s with pos := tokens.size-1-policyWidth tokens}).1
  return (← Pass.finish typePolicy s).1.2

end Logical
end Vive.Surface.Frame
