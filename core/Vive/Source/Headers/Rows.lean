-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Comments
import Vive.Source.Syntax

namespace Vive.Source.Headers
open Rows (Row Cursor)

/-- Collect nonempty code rows to the dedent or explicit terminator. -/
def codeBody (text : String) (c : Cursor) (d : Declaration) (layout := false) : Except String (Cursor × Declaration) := do
  if _h : c.byte < text.utf8ByteSize then
    let r := c.row text
    if codeBoundary layout r.slice then return ((if layout then c else r.after),d)
    let ws := lineTokens r.slice
    let d := if ws.isEmpty then d else {d with body := d.body.push ⟨r.number,.text ws,d.header.file,1⟩}
    codeBody text r.after d layout
  else if layout then return (c,d)
  else d.header.problem "expected end after code names"
termination_by text.utf8ByteSize - c.byte
decreasing_by
  have := Rows.lineEnd_ge text c.byte
  simp only [r,Cursor.row,Row.after]
  omega

/-- Each untyped member gets its own row, so `columns` can name a
    member without declaring a schema. Columns retain the header site. -/
def catalogRows (header : Line) (schema : List String) (body : Array Line) : Array Line :=
  if schema.isEmpty then body.flatMap fun row =>
    row.words.toArray.map fun name => {row with content := .text [name]}
  else #[{header with content := .text schema}] ++ body

def catalogDeclaration (form : Catalog) (header : Line) (read : Bool → Array Line) : Declaration :=
  match form with
  | .block => {header,body:=read false}
  | .row opts first rest =>
    {header := {header with content := .text opts},body := #[{header with content := .text (first :: rest)}]}
  | .layout opts fields =>
    {header := {header with content := .text opts},body := catalogRows header fields (read true)}

/-- All catalog forms share column and member admission. -/
def codeDeclaration (source : String) (after : Cursor) (header : Line) : Except String (Cursor × Declaration) := do
  let form := catalog header.words
  if form.isInline then return (after, catalogDeclaration form header fun _ => #[])
  let (stop,raw) ← codeBody source after {header} form.schema?.isSome
  return (stop, catalogDeclaration form header fun _ => raw.body)

end Vive.Source.Headers
