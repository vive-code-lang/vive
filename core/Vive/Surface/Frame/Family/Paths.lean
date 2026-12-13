-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Cells
import Vive.Surface.Frame.Family.Integer

/-! A place remains a single cell through nested substitutions. Restore
    its selector delimiters before reading a static or runtime expression. -/
namespace Vive.Surface.Frame

namespace Selector

/-- Keep identifier characters, the private prefix and a marked index
    together. Field, index and code qualifiers form separate tokens. -/
def inName (c : Char) :=
  c.isAlphanum || c == '_' || c == '-' || c == '#' || c == '`' || c == '@'

def joined (number : Bool) (x y : Char) :=
  x == ':' && y == ':' || inName x && inName y && !(number && x == '-')

/-- A positive integer is already a single token. Paths start with
    an identifier and negative values need a separate sign. -/
def words (s : String) :=
  if s.front.isDigit then [s] else
  (s.toList.splitBy (joined (s.front == '(' || s.front == '-'))).map String.mk

end Selector

def Family.operandCell (s : String) :=
  pathCell s || (integerCell? s).isSome

/-- Each part carries the position of the substituted name. Give the
    last part its width to preserve adjacency to the next token. -/
def selectorParts (t : Token) : List Token :=
  let cell := integerCell? t.text
  if cell.isSome || Family.pathCell t.text then
    let (text,role) := match cell with
      | some (some ty,n) => (if n < 0 then "(" ++ toString n ++ ")" else toString n, TokenRole.integer ty)
      | _ => (t.text,t.role)
    let words := Selector.words text
    let count := words.length
    words.mapIdx fun i text =>
      {t with text, role := if i == 0 then role else t.role, width := if i+1 == count then t.width else 0}
  else [t]

private def selected (ts : Array Token) :=
  -- Decode a selected integer once, while splitting the operands.
  ts.any fun t => Family.pathCell t.text ||
    (t.text.utf8ByteSize > 1 && (t.text.front == '(' || t.text.front == '-'))

/-- Append selected parts directly to the destination token array. -/
def splitOperands (ts : Array Token) :=
  ts.foldl (fun out t => (selectorParts t).foldl Array.push out) (Array.mkEmpty ts.size)

/-- An initializer or a condition contains no trailing source marker. -/
def selectOperands (ts : Array Token) :=
  if selected ts then splitOperands ts else ts

/-- A complete body retains its marker and the original end position. -/
def selectPaths (ts : Array Token) : Array Token :=
  if selected ts then
    match ts.back? with
    | none => ts
    | some marker => (splitOperands ts.pop).push marker
  else ts

end Vive.Surface.Frame
