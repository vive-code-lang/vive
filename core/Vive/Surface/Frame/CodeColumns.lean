-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Zipped
import Vive.Surface.Frame.CodeColumns.Cells

namespace Vive.Surface.Frame.CodeColumns
open Source (Line Declaration)

abbrev Tables := Array (Array Line)

structure Row where
  values : Array String
  tables : Tables

structure Matrix where
  rows : Array Line
  tables : Tables

@[inline] def Row.append (codes : Codes) (fields : Array Column) (source site : Line) (row : Row)
    (raw : String) : Except String Row := do
  let j := row.values.size
  let col := fields[j]!
  let v ← cell codes site col raw
  let tables := if col.width.isSome then row.tables.modify j (·.push {source with content := .text [v]})
    else row.tables
  return ⟨row.values.push v,tables⟩

def Matrix.append (codes : Codes) (fields : Array Column) (locate : Line → Line) (m : Matrix)
    (source : Line) : Except String Matrix := do
  let site := locate source
  let key :: items := source.words | invalidCodeRow site "missing code name"
  let name := Vive.Text.before key '='
  unless items.length == fields.size do invalidCodeRow site (arityError name fields.size items)
  let row ← items.foldlM (Row.append codes fields source site) ⟨#[],m.tables⟩
  return ⟨m.rows.push {source with content := .text (name :: row.values.toList)},row.tables⟩

def Matrix.declarations (m : Matrix) (d : Declaration) (fields : Array Column) : Array Declaration :=
  Analysis.Zipped.foldlArray fields m.tables #[{d with body := m.rows}] fun result column values =>
    match column.table d.header d.exported values with
    | none => result
    | some table => result.push table

/-- Numeric attributes use ordinary indexed tables. Keep the resolved columns
    in the exported vocabulary so a header-only consumer sees the same rows. -/
def elaborate (codes : Codes) (d : Declaration) (locate : Line → Line) : Except String (Array Declaration) := do
  let fields ← columns d locate
  if fields.isEmpty then return #[d]
  let init : Matrix := ⟨#[d.body[0]!],Array.replicate fields.size #[]⟩
  let result ← d.body.foldlM (Matrix.append codes fields locate) init (start := 1)
  return result.declarations d fields

end Vive.Surface.Frame.CodeColumns
