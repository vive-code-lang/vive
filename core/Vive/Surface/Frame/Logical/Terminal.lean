-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Cursor
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.Logical.ColumnTest

/-! A final value or tuple appears at the procedure's indentation. Calls are resolved against their signatures. -/
namespace Vive.Surface.Frame.Logical
namespace Terminal

/-- Look past the names of a receiver or a qualified operation to
    distinguish a field value from written arguments. -/
def pathEnd (ts : Array Token) (i stop : Nat) : Nat :=
  if i+1 < stop && ts[i]!.text == "." && placeName ts[i+1]!.text then
    pathEnd ts (i+2) stop
  else if live : i < stop ∧ i < ts.size ∧ ts[i]!.text == "[" then
    have := Template.bracket_bounds ts i 0 live.2.1
    pathEnd ts (Template.bracketEnd ts i 0) stop
  else i
termination_by stop-i
decreasing_by all_goals simp_all; omega

private def statementTokens (ts : Array Token) (i stop : Nat) : Bool := Id.run do
  for j in [i:stop] do
    if ["=",":=",";","{","}","=>","->"].contains ts[j]!.text then return true
  return false

def value (ts : Array Token) (i stop : Nat) (clause := false) (call := false) : Bool := Id.run do
  let first := ts[i]!.text
  let j := pathEnd ts (i+1) stop
  let receiver := j > i+1 && Calls.adjacent ts (i+1)
  let staticCall := first == "static" && ts[i+1]?.any (·.text == "(")
  if !clause && (first == "stop" || Calls.callee ts i stop != i ||
      (Calls.reserved.contains first && !receiver && !staticCall)) then return false
  if statementTokens ts i stop then return false
  if clause && first == "try" then return true
  if first == "." then return ts[i+1]!.text == "("
  if ["(","[","!","~","-","::"].contains first then return true
  if !(Calls.atom ts i) then return first == ":" && ts[i+1]!.text == ":"
  if j >= stop then return j == stop
  let op := ts[j]!.text
  if op == "in" || op == "::" then return true
  if op == ":" then return ts[j+1]!.text == ":"
  if op == "(" then return clause || call || (ColumnTest.start? ts i).isSome
  if op == "<" && (Parser.angleEnd ts (j+1) 1).isSome then return clause || call
  return Parser.power op > 0 && (op != "-" || !Calls.adjacent ts j)

/-- An outermost final statement is followed by the closing brace
    and the end marker. Return the end of its operand phrase. -/
def outerStop? (ts : Array Token) : Option Nat := do
  let i := ts.size-3
  guard (ts[i]?.any (·.text == ";") && ts[i+1]?.any (·.text == "}"))
  return i

def valueRow (ts : Array Token) (start stop : Nat) :=
  start < stop && Rows.stop ts start >= stop && value ts start stop (call := true)

end Terminal
end Vive.Surface.Frame.Logical
