-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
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
  let raw : Declaration := {header := line}
  unless starts raw.words do return raw
  let name := raw.words[1]!
  unless validMember name do Surface.Frame.invalidCodeRow line "expected a table name, with backticks if it contains a hyphen"
  let header := if name.front != '`' then line else
    let words := line.words.set (line.words.idxOf "table" + 1) (memberName name)
    {line with content := .text words}
  let decl : Declaration := {header}
  if decl.words.length != 2 then return decl
  let next := (Rows.seek row.slice.str (fun s => !Rows.blank s) row.after).2
  let some schema := next.filter (fun r => !Rows.topLevel r.slice)
    | line.problem "expected indented table columns"
  return {decl with body := #[⟨schema.number,lineTokens schema.slice,line.file,1⟩]}

private def columns (decl : Declaration) : Except String (Array Column) := do
  let ["table",name] := decl.words | do
    let ["table",name,ty] := decl.words | decl.header.problem "expected a table name and type"
    return #[⟨name,name,← Column.parseEncoding decl.header ty⟩]
  let some schema := decl.body[0]? | decl.header.problem "expected table columns"
  let "columns" :: fields := schema.words | schema.problem "expected table columns"
  if fields.isEmpty then schema.problem "expected a named table column"
  let fields ← readColumns name schema (sharedTypes fields) Core.IR.WordWidth.storageName
  for col in fields do
    unless col.width.isSome do schema.problem s!"expected a numeric type for '{col.name}'"
  return fields

def declare (tables : Surface.Frame.Tables) (decl : Declaration)
    (group? : Option Surface.Frame.CodeGroup := none) : Except String Surface.Frame.Tables :=
  match decl.words with
  | ["table",name,ty] => .ok (tables.insert name (kind ty))
  | ["table",name,_,"offsets",offsets,_] => .ok ((tables.insert name (.rows offsets)).insert offsets .word)
  | ["table",owner] => do
    let mut tables := tables
    for col in ← columns decl do
      if (group?.bind (·.column? col.field)).isSome then
        decl.header.problem s!"duplicate column '{owner}::{col.field}' in codes and table"
      let some kind := col.numericKind? | decl.header.problem "expected a numeric table"
      tables := tables.insert col.name kind
    return tables
  | _ => .ok tables

/-- Keep the original source row for every cell and the original visibility
    for every resulting lookup. A single typed table allows multiple cells
    per line. A schema assigns one cell of a row to each named column. -/
def expand (decl : Declaration) : Except String (Array Declaration) := do
  let fields ← columns decl
  let flat := decl.words.length == 3
  let contents ←
    if flat then fields.mapM fun col => decl.body.mapM fun row => do
      let bits ← row.words.mapM (cell {} row col)
      return {row with content := .text bits}
    else
      let cols := fields.toList
      decl.body.foldlM (start := 1) (init := Array.replicate fields.size (#[] : Array Line)) fun data row => do
        let inputs := row.words
        unless inputs.length == fields.size do
          row.problem s!"expected {fields.size} table cells, got {inputs.length}"
        Analysis.Indexed.foldPairsM cols inputs data fun acc j col raw => do
          let bits ← cell {} row col raw
          return acc.modify j (·.push {row with content := .text [bits]})
  fields.mapIdxM fun j col => do
    let some width := col.width | decl.header.problem "expected a numeric table"
    return col.table decl.header (!decl.isPrivate) width contents[j]! (if flat then .cell else .column)

def authored (row : Rows.Row) (decl : Declaration) : Declaration :=
  (Headers.codeBody row.slice.str row.after {header := decl.header}).2

def read (row : Rows.Row) (decl : Declaration) : Except String (Array Declaration) := do
  let d := authored row decl
  if starts d.words then expand d
  else return (← Blocks.finishBlock {file := d.header.file} d).declarations

end Vive.Source.NumericTables
