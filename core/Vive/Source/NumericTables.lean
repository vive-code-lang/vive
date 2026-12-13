-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Blocks
import Vive.Source.Headers.Rows
import Vive.Surface.Frame.CodeColumns.Cells

/-! Dense numeric data lowers to ordinary literal lookup procedures.
    Floating cells use the same rounding and result type as code columns. -/
namespace Vive.Source.NumericTables
open Surface.Frame.CodeColumns
open Surface.Frame (TableKind)

def kind : String → TableKind
  | "f32" => .floating .binary32
  | "f64" => .floating .binary64
  | _ => .word

def starts : List String → Bool
  | ["table",_] | ["table",_,"f32"] | ["table",_,"f64"] => true
  | _ => false

/-- Keep just the schema until the body pass reads the original cells. -/
def header (row : Rows.Row) (line : Line) : Except String Declaration := do
  let decl : Declaration := {header := line}
  if decl.words.length != 2 then return decl
  let next := (Rows.seek row.slice.str (fun s => !(lineTokens s).isEmpty) row.after).2
  let some schema := next.filter (fun r => !Rows.topLevel r.slice)
    | line.problem "expected indented table columns"
  return {decl with body := #[⟨schema.number,lineTokens schema.slice,line.file,1⟩]}

/-- Leave the next declaration for the header pass. -/
def stop (text : String) (start : Rows.Cursor) :=
  (Rows.seek text Rows.topLevel start).1

private def columns (decl : Declaration) : Except String (Array Column) := do
  let ["table",name] := decl.words | do
    let ["table",name,ty] := decl.words | decl.header.problem "expected a table name and type"
    return #[⟨name,name,← Column.parseEncoding decl.header ty⟩]
  let some schema := decl.body[0]? | decl.header.problem "expected table columns"
  let "columns" :: fields := schema.words | schema.problem "expected table columns"
  if fields.isEmpty then schema.problem "expected a named table column"
  let fields ← readColumns name schema fields
  for col in fields do
    unless col.width.isSome do schema.problem s!"expected a numeric type for '{col.name}'"
  return fields

def declare (tables : Surface.Frame.Tables) (decl : Declaration) : Except String Surface.Frame.Tables := do
  let mut tables := tables
  for col in ← columns decl do
    let some (name,kind) := col.numericTable? | decl.header.problem "expected a numeric table"
    tables := tables.insert name kind
  return tables

/-- Keep the original source row for every cell and the original visibility
    for every resulting lookup. A single typed table allows multiple cells
    per line. A schema assigns one cell of a row to each named column. -/
def expand (decl : Declaration) : Except String (Array Declaration) := do
  let fields ← columns decl
  let flat := decl.words.length == 3
  let mut contents := Array.replicate fields.size (#[] : Array Line)
  for i in [(if flat then 0 else 1):decl.body.size] do
    let row := decl.body[i]!
    let cells := row.words.toArray
    if !flat && cells.size != fields.size then
      row.problem s!"expected {fields.size} table cells, got {cells.size}"
    for (col,j) in fields.zipIdx do
      let raw := if flat then row.words else [cells[j]!]
      let bits ← raw.mapM (cell {} row col)
      contents := contents.modify j (·.push {row with content := .text bits})
  let mut result := #[]
  for (col,rows) in fields.zip contents do
    let some d := col.table decl.header (!decl.isPrivate) rows flat | decl.header.problem "expected a numeric table"
    result := result.push d
  return result

def authored (row : Rows.Row) (decl : Declaration) : Except String Declaration := do
  let (_,raw) ← Headers.codeBody row.slice.str row.after {header := decl.header} true
  -- Keep type annotations from the lexical column defaults in the header.
  let rows := if let some schema := decl.body[0]? then raw.body.set! 0 schema else raw.body
  return {raw with body := rows}

def read (row : Rows.Row) (decl : Declaration) : Except String (Array Declaration) := do
  let d ← authored row decl
  if starts d.words then expand d
  else return (← Blocks.finishBlock {file := d.header.file} d).declarations

end Vive.Source.NumericTables
