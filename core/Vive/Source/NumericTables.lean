-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

/-- A header retains at most the schema. The second pass reads the cells
    from their original source locations and checks the terminating row. -/
def header (row : Rows.Row) (line : Line) : Except String Declaration := do
  let decl : Declaration := {header := line}
  if decl.words.length == 3 then return decl
  let some schema := (Rows.seek row.slice.str (fun s => !(lineTokens s).isEmpty) row.after).2
    | line.problem "expected table columns"
  return {decl with body := #[⟨schema.number,lineTokens schema.slice,line.file,1⟩]}

/-- Stop after the first marker, scanning data rows without tokenizing cells. -/
def stop (text : String) (start : Rows.Cursor) :=
  (Rows.seekBy text (fun current done_ =>
    if done_ then none else some (codeEnd current.slice)) start false).1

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
    let key := if let ["table",root] := decl.words then (Surface.ColumnName.mk root col.field).qualified else name
    tables := tables.insert key kind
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
    let selector : Surface.ColumnName := ⟨decl.words[1]!,col.field⟩
    let col := if flat then col else {col with name := selector.worker}
    let some d := col.table decl.header rows | decl.header.problem "expected a numeric table"
    let ty := match col.encoding with
      | .floating p => p.spelling
      | _ => d.words[2]!
    let visibility := if decl.isPrivate then ["private"] else []
    let sourceName? := if flat then none else some selector.qualified
    result := result.push {d with header := {d.header with content := .text (visibility ++ d.words)},tableType? := some (.cell ty),sourceName?}
  return result

def read (row : Rows.Row) (decl : Declaration) : Except String (Array Declaration) := do
  let (_,raw) ← Headers.codeBody row.slice.str row.after {header := decl.header}
  -- Keep type annotations from the lexical column defaults in the header.
  let rows := if let some schema := decl.body[0]? then raw.body.set! 0 schema else raw.body
  expand {raw with body := rows}

end Vive.Source.NumericTables
