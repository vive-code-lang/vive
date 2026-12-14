-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.ResultOrder
import Vive.Surface.Column
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Frame.Operands

namespace Vive.Surface.Frame

namespace TupleColumns
open scoped Vive.Analysis.ResultOrder

/-- A spaced marker and a finite column are distinct from an
    indexed place or a window named `each`. -/
def column? (ts : Array Token) (i : Nat) : Option Column := do
  let t ← ts[i]?
  guard (t.text == "each" && (i == 0 || ![".","::"].contains ts[i-1]!.text))
  let col ← Column.read? ts (i+1)
  guard (Column.separated ts (i+1))
  return col

abbrev Columns := List (Nat × Column)

def collect (path : String) (ts : Array Token) (width i : Nat) (out : Columns := []) : Except String (Columns × Nat) :=
  if h : i < ts.size then
    let t := ts[i]
    if t.text == ";" || t.text == "<eof>" then .ok (out.reverse,i)
    else match column? ts i with
      | none => collect path ts width (i+1) out
      | some col =>
        if col.cells.size == width then collect path ts width (max (i+1) col.stop) ((i,col)::out)
        else failAt path t.toSite "S_SYNTAX" s!"expected {width} cells in 'each', found {col.cells.size}"
  else .ok (out.reverse,ts.size-1)
termination_by ts.size-i
decreasing_by all_goals omega

/-- Select the same position in every column, including those inside
    the selected expression. -/
def select (path : String) (ts : Array Token) (row pos stop : Nat) (columns : Columns)
    (out : Array Token := #[]) : Except String (Array Token) := do
  match columns with
  | [] => return out ++ ts.extract pos (stop+1)
  | (first,col)::rest =>
    let cell := col.cells[row]!
    let chosen ← if col.grouped then do
        let (inside,last) ← collect path cell col.cells.size 0
        if inside.isEmpty then pure cell else select path cell row 0 last inside #[]
      else pure cell
    select path ts row col.stop stop rest (out ++ ts.extract pos first ++ chosen)
partial_fixpoint

def operand (source : Cursor) (columns : Columns) (stop row : Nat) : Parse Expr := do
  let cell ← liftM (select source.path source.tokens row source.pos stop columns)
  let tokens := Logical.markedInputs cell
  modify fun s => {s with tokens, pos := 0}
  let value ← resultOperand
  unless (← get).pos+1 == tokens.size do syntaxError (← peek) "expected one expression with 'each'"
  return value

end TupleColumns

/-- Replay the ordinary operand parser with the selected tokens at their
    original locations, then let tuple staging publish the values. -/
def eachOperands? (width : Nat) : Parse (Option (Array Expr)) := do
  if width < 2 then return none
  let cursor ← get
  let (columns,stop) ← liftM (TupleColumns.collect cursor.path cursor.tokens width cursor.pos)
  if columns.isEmpty then return none
  let mut values := #[]
  for row in [:width] do
    values := values.push (← TupleColumns.operand cursor columns stop row)
  modify fun s => {s with tokens := cursor.tokens, pos := stop}
  return some values

end Vive.Surface.Frame
