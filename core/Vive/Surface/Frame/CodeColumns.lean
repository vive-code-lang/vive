-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Cells

namespace Vive.Surface.Frame.CodeColumns
open Source (Line Declaration)

/-- Retain resolved cells in source order for the vocabulary and its numeric tables. -/
structure Row where
  header : Line
  values : Array String

def Row.read (codes : Codes) (columns : List Column) (width : Nat) (locate : Line → Line)
    (rows : Array Row) (source : Line) : Except String (Array Row) := do
  let site := locate source
  let key :: items := source.words | invalidCodeRow site "missing code name"
  let name := Vive.Text.before key '='
  unless items.length == width do invalidCodeRow site (arityError name width items)
  let values ← readCells columns items (Array.mkEmpty width) (cell codes site)
  return rows.push ⟨{source with content := .text (name :: values.toList)},values⟩

/-- Byte columns stay in the header. Each numeric table keeps the original cell sites. -/
def declarations (d : Declaration) (fields : Array Column) (rows : Array Row) : Array Declaration :=
  let body := rows.foldl (fun out row => out.push row.header) ((Array.mkEmpty d.body.size).push d.body[0]!)
  let tables := fields.toList.zipIdx.filterMap fun (col,j) =>
    col.width.map fun width =>
      col.table d.header d.exported width (rows.map fun row => {row.header with content := .text [row.values[j]!]})
  ({d with body} :: tables).toArray

def elaborate (codes : Codes) (d : Declaration) (locate : Line → Line) : Except String (Array Declaration) := do
  let fields ← columns d locate
  if fields.isEmpty then return #[d]
  let rows ← d.body.foldlM (Row.read codes fields.toList fields.size locate) (Array.mkEmpty d.body.size) (start := 1)
  return declarations d fields rows

end Vive.Surface.Frame.CodeColumns
