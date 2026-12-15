-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Catalog
import Vive.Source.Syntax

namespace Vive.Source.Headers
open Rows (Row Cursor)

/-- A name list and a byte cell can each open a group across a dedent. -/
def memberDepth (depth : Nat) (ws : List String) :=
  if depth == 0 && !ws.contains "(" then 0
  else ws.foldl (fun n w => Surface.Frame.Logical.Rows.depthAfter w n) depth

def codeBody (text : String) (c : Cursor) (d : Declaration)
    (depth := 0) : Cursor × Declaration :=
  if _h : c.byte < text.utf8ByteSize then
    let r := c.row text
    if depth == 0 && Rows.topLevel r.slice then (c,d) else
    let ws := lineTokens r.slice
    let d := if ws.isEmpty then d else {d with body := d.body.push ⟨r.number,.text ws,d.header.file,1⟩}
    codeBody text r.after d (memberDepth depth ws)
  else (c,d)
termination_by text.utf8ByteSize - c.byte
decreasing_by exact c.progress _h

/-- Merge a member assignment written with spaces around the equals sign. -/
@[inline] def assignmentWord (left : String) : List String → List String
  | right :: tail =>
    if left.back == '=' || right.front == '=' then (left ++ right) :: tail
    else left :: right :: tail
  | [] => [left]

@[inline] def memberRow (row : Line) : Line :=
  if row.words.any (fun word => word.front == '=' || word.back == '=') then
    {row with content := .text (row.words.foldr assignmentWord [])}
  else row

/-- Attach the ordered words of a group at its first site. Finish the
    last group even at EOF so ordinary cell errors keep that site. -/
def gatherMembers (rows : Array Line) (i start depth : Nat) (out : Array Line) : Array Line :=
  if h : i < rows.size then
    let row := rows[i]
    let depth := memberDepth depth row.words
    if depth != 0 && i+1 < rows.size then gatherMembers rows (i+1) start depth out
    else
      let joined := if i == start && depth == 0 then row else
        let first := rows[start]!
        let more := rows.foldr (fun r ws => r.words ++ ws) [] (i+1) (start+1)
        {first with content := .text (first.words ++ more)}
      gatherMembers rows (i+1) (i+1) 0 (out.push (memberRow joined))
  else out
termination_by rows.size - i

/-- An inline schema keeps the declaration's site. -/
def catalogRows (header : Line) (schema : List String) (body : Array Line) : Array Line :=
  let out := Array.mkEmpty (body.size + 1)
  gatherMembers body 0 0 0 (if schema.isEmpty then out else out.push {header with content := .text schema})

def catalogDeclaration (form : Catalog) (header : Line) (body : Array Line) : Declaration :=
  match form with
  | .row opts first rest =>
    {header := {header with content := .text opts},body := #[memberRow {header with content := .text (first :: rest)}]}
  | .layout opts fields =>
    {header := {header with content := .text opts},body := catalogRows header fields body}

def codeDeclaration (source : String) (after : Cursor) (header : Line) : Cursor × Declaration :=
  let form := catalog header.words
  if form.isInline then (after,catalogDeclaration form header #[]) else
  let (stop,raw) := codeBody source after {header}
  (stop,catalogDeclaration form header raw.body)

end Vive.Source.Headers
