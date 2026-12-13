-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Catalog
import Vive.Source.Syntax

namespace Vive.Source.Headers
open Rows (Row Cursor)

/-- The next declaration starts at the first nonempty dedented row. -/
def codeBody (text : String) (c : Cursor) (d : Declaration) (stop : Substring → Bool := Rows.topLevel) : Cursor × Declaration :=
  if _h : c.byte < text.utf8ByteSize then
    let r := c.row text
    if stop r.slice then (c,d) else
    let ws := lineTokens r.slice
    let d := if ws.isEmpty then d else {d with body := d.body.push ⟨r.number,.text ws,d.header.file,1⟩}
    codeBody text r.after d stop
  else (c,d)
termination_by text.utf8ByteSize - c.byte
decreasing_by exact c.progress _h

/-- Merge a member assignment written with spaces around the equals sign. -/
def assignmentWord (left : String) : List String → List String
  | right :: tail =>
    if left.endsWith "=" || right.startsWith "=" then (left ++ right) :: tail
    else left :: right :: tail
  | [] => [left]

def memberRow (row : Line) : Line :=
  if row.words.any (fun word => word.startsWith "=" || word.endsWith "=") then
    {row with content := .text (row.words.foldr assignmentWord [])}
  else row

/-- An inline schema has the declaration's site. An indented schema
    and each row of members keep their own sites. -/
def catalogRows (header : Line) (schema : List String) (body : Array Line) : Array Line :=
  if schema.isEmpty then body else #[{header with content := .text schema}] ++ body

def catalogDeclaration (form : Catalog) (header : Line) (body : Array Line) : Declaration :=
  match form with
  | .row opts first rest =>
    {header := {header with content := .text opts},body := #[memberRow {header with content := .text (first :: rest)}]}
  | .layout opts fields =>
    {header := {header with content := .text opts},body := catalogRows header fields (body.map memberRow)}

def codeDeclaration (source : String) (after : Cursor) (header : Line) : Cursor × Declaration :=
  let form := catalog header.words
  if form.isInline then (after,catalogDeclaration form header #[]) else
  let (stop,raw) := codeBody source after {header}
  (stop,catalogDeclaration form header raw.body)

end Vive.Source.Headers
