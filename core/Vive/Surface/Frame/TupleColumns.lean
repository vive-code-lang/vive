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
  let col ← Surface.Column.read? ts (i+1)
  guard (Surface.Column.separated ts (i+1))
  return col

private abbrev Columns := Array (Nat × Surface.Column)

private def collect (ts : Array Token) (width start : Nat) : Parse (Columns × Nat) := do
  let mut columns := #[]
  let mut next := start
  for h : i in [start:ts.size] do
    if i < next then continue
    let t := ts[i]
    if t.text == ";" || t.text == "<eof>" then return (columns,i)
    let some col := eachColumn? ts i | continue
    unless col.cells.size == width do
      Surface.syntaxError t s!"expected {width} cells in 'each', found {col.cells.size}"
    columns := columns.push (i,col)
    next := col.stop
  return (columns,ts.size-1)

open scoped Vive.Surface.Pass.Recursion in
/-- Select the same destination in every column, including one in a
    projected expression. A nested column always has the outer width. -/
private def select (ts : Array Token) (row start stop : Nat) (columns : Columns) : Parse (Array Token) := do
  let mut tokens := #[]
  let mut pos := start
  for (i,col) in columns do
    let mut cell := col.cells[row]!
    if col.grouped then
      let (inside,last) ← collect cell col.cells.size 0
      unless inside.isEmpty do cell ← select cell row 0 last inside
    tokens := tokens ++ ts.extract pos i ++ cell
    pos := col.stop
  return tokens ++ ts.extract pos (stop+1)
partial_fixpoint

/-- Replay the ordinary operand parser with the selected tokens at their
    original locations, then let tuple staging publish the values. -/
def eachOperands? (width : Nat) : Parse (Option (Array Expr)) := do
  if width < 2 then return none
  let cursor ← get
  let ts := cursor.tokens
  let (columns,stop) ← collect ts width cursor.pos
  if columns.isEmpty then return none
  let mut values := #[]
  for row in [:width] do
    let tokens ← select ts row cursor.pos stop columns
    -- A selected cell may be inside a whitespace-delimited indexed argument.
    let tokens := Logical.markedInputs tokens
    modify fun s => {s with tokens, pos := 0}
    values := values.push (← resultOperand)
    unless (← get).pos + 1 == tokens.size do
      Surface.syntaxError (← Surface.peek) "expected one expression with 'each'"
  modify fun s => {s with tokens := ts, pos := stop}
  return some values

end Vive.Surface.Frame
