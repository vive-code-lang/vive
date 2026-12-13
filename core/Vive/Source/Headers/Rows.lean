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

private def moreRows (rows : List Line) (depth count : Nat) : Nat :=
  match rows with
  | [] => count
  | row :: tail =>
    if depth == 0 then count else moreRows tail (memberDepth depth row.words) (count+1)

/-- Attach all operands, in order, at the site of the first row. -/
def gatherMembers (rows : List Line) (out : Array Line) : Array Line :=
  match rows with
  | [] => out
  | row :: tail =>
    let depth := memberDepth 0 row.words
    if depth == 0 then gatherMembers tail (out.push row) else
      let n := moreRows tail depth 0
      let joined := row.words ++ (tail.take n).flatMap (·.words)
      gatherMembers (tail.drop n) (out.push {row with content := .text joined})
termination_by rows.length

def joinedMembers (rows : Array Line) :=
  if rows.any (fun r => memberDepth 0 r.words != 0) then gatherMembers rows.toList #[] else rows

/-- Merge a member assignment written with spaces around the equals sign. -/
def assignmentWord (left : String) : List String → List String
  | right :: tail =>
    if left.back == '=' || right.front == '=' then (left ++ right) :: tail
    else left :: right :: tail
  | [] => [left]

def memberRow (row : Line) : Line :=
  if row.words.any (fun word => word.front == '=' || word.back == '=') then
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
    {header := {header with content := .text opts},body := catalogRows header fields ((joinedMembers body).map memberRow)}

def codeDeclaration (source : String) (after : Cursor) (header : Line) : Cursor × Declaration :=
  let form := catalog header.words
  if form.isInline then (after,catalogDeclaration form header #[]) else
  let (stop,raw) := codeBody source after {header}
  (stop,catalogDeclaration form header raw.body)

end Vive.Source.Headers
