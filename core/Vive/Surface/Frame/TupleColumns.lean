-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Column
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Frame.Operands

namespace Vive.Surface.Frame

/-- A spaced marker and a finite column are distinct from an
    indexed place or a window named `each`. -/
private def eachColumn? (ts : Array Token) (i : Nat) : Option Surface.Column := do
  let t ← ts[i]?
  guard (t.text == "each" && (i == 0 || ![".","::"].contains ts[i-1]!.text))
  let bracket ← ts[i+1]?
  guard (bracket.line == t.line && Surface.Column.separated ts (i+1))
  Surface.Column.read? ts (i+1)

/-- In a multi-place assignment, `each [x y]` supplies one source
    cell per destination. Replay the ordinary operand parser with the
    original tokens and locations, then let tuple staging publish the values. -/
def eachOperands? (width : Nat) : Parse (Option (Array Expr)) := do
  if width < 2 then return none
  let cursor ← get
  let ts := cursor.tokens
  let mut columns : Array (Nat × Surface.Column) := #[]
  let mut stop := ts.size - 1
  let mut braces := 0
  for h : i in [cursor.pos:ts.size] do
    let t := ts[i]
    if (braces == 0 && t.text == ";") || t.text == "<eof>" then
      stop := i
      break
    if t.text == "{" then braces := braces + 1
    if t.text == "}" then braces := braces - 1
    let some col := eachColumn? ts i | continue
    unless col.cells.size == width do
      Surface.syntaxError t s!"expected {width} cells in 'each', found {col.cells.size}"
    columns := columns.push (i,col)
  if columns.isEmpty then return none
  let mut values := #[]
  for row in [:width] do
    let mut tokens := #[]
    let mut pos := cursor.pos
    for (i,col) in columns do
      tokens := tokens ++ ts.extract pos i ++ col.cells[row]!
      pos := col.stop
    tokens := tokens ++ ts.extract pos (stop+1)
    -- A selected cell may be inside a whitespace-delimited indexed argument.
    tokens := Logical.markedInputs tokens tokens
    modify fun s => {s with tokens, pos := 0}
    values := values.push (← resultOperand)
    unless (← get).pos + 1 == tokens.size do
      Surface.syntaxError (← Surface.peek) "expected one expression with 'each'"
  modify fun s => {s with tokens := ts, pos := stop}
  return some values

end Vive.Surface.Frame
