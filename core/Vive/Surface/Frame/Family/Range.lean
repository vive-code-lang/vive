-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.StaticWord
import Vive.Surface.Frame.Logical.Calls

/-! A range endpoint is a single token, a selected name or a parenthesized
    static expression. Locate it before introducing the loop binders. -/
namespace Vive.Surface.Frame.Family

def rangeMark (t : Token) := t.text == ".." || t.text == "..="

/-- On a line break, stop at the nearest unmatched opening parenthesis. -/
def openAt (ts : Array Token) (i : Nat) (closed := 0) : Bool :=
  match i with
  | 0 => false
  | k+1 =>
    let mark := Logical.Rows.singleByte ts[k]!.text
    if mark == Lexer.ascii '(' then closed == 0 || openAt ts k (closed-1)
    else if mark == Lexer.ascii ')' then openAt ts k (closed+1)
    else openAt ts k closed

/-- Outside parentheses a new row can start a splice after a named selection. -/
def explicitRange (ts : Array Token) (i : Nat) :=
  ts[i]?.any fun t => rangeMark t && (ts[i-1]!.line == t.line || openAt ts i)

namespace Range

/-- Return the position of the last selected member or column. -/
def memberEnd? (ts : Array Token) (line i : Nat) : Option Nat :=
  if h : i+1 < ts.size then
    let sep := ts[i]
    let t := ts[i+1]
    if (sep.text == "." || sep.text == "::") && (sep.line == line && t.line == line || openAt ts i) &&
        (Identifier.valid t.text || t.text.front == '`' || t.text.contains '{' || (sep.text == "::" && t.text == "*")) then
      some ((memberEnd? ts t.line (i+2)).getD (i+1))
    else none
  else none
termination_by ts.size-i
decreasing_by omega

/-- Extra tokens following the first one. A selector forwarded as a
    single table cell needs evaluation even though its width is one. -/
def extra? (ts : Array Token) (i : Nat) : Option Nat := do
  let t ← ts[i]?
  if t.text == "(" then
    let close ← elementEnd? ts (i+1) [")"]
    return close-i
  if let some last := memberEnd? ts t.line (i+1) then return last-i
  if operandCell t.text || t.text.contains ':' then return 0
  none

def next (ts : Array Token) (i : Nat) := i + (extra? ts i).getD 0 + 1

def dots? (ts : Array Token) (i : Nat) : Option Nat := do
  let t ← ts[i]?
  if rangeMark t then return i
  let j := next ts i
  guard (explicitRange ts j)
  return j

/-- Computed endpoints can read the code families visible at this site. -/
def computed (ts : Array Token) (i : Nat) : Bool :=
  (dots? ts i).any fun j => (j != i && (extra? ts i).isSome) || (extra? ts (j+1)).isSome

def value (scope : StaticWord.Scope) (s : Cursor) (size : Nat) : Except String Nat := do
  let site := s.tokens[s.pos]!.toSite
  let stop := Logical.Calls.through (s.pos+size) (fun i => s.tokens[i]?.any (·.text != "<eof>")) s.pos
  let n ← StaticWord.named scope s.path (s.tokens.extract s.pos stop) site
  if n.number < 0 then failAt s.path site "S_SYNTAX" "negative static range bound"
  else return n.number.toNat

end Range
end Vive.Surface.Frame.Family
