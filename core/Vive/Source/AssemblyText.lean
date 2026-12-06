-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows

/-! Literal rows share the ordinary GNU template and operand checks.
    An explicit pipe keeps the author's template spelling. -/
namespace Vive.Source.AssemblyText

def header (row : Substring) : Bool :=
  match row.trimLeft.dropPrefix? "instructions".toSubstring with
  | none => false
  | some rest => rest.trimLeft.isEmpty || rest.trimLeft.front == '#'

def width (row : Substring) := row.trimLeft.startPos.byteIdx - row.startPos.byteIdx

def blank (row : Substring) := row.trimLeft.isEmpty || row.trimLeft.front == '#'

def inside (row : Substring) (indent : Nat) := blank row || width row > indent

/-- Named operands, their one-letter modifiers and unique labels survive.
    GNU template punctuation and register percent signs are otherwise literal. -/
private def quote : List Char → List Char
  | [] => []
  | '%' :: tail =>
    let placeholder := match tail with
      | '[' :: _ | '=' :: _ => true
      | c :: '[' :: _ => c.isAlpha
      | _ => false
    if placeholder then '%' :: quote tail else '%' :: '%' :: quote tail
  | c :: tail =>
    if c == '{' || c == '}' then '%' :: c :: quote tail else c :: quote tail

def payload (row : Substring) :=
  let s := row.trimLeft
  if s.front == '|' then (s.drop 1).trimLeft.toString else String.mk (quote s.toString.toList)

def member (file : Option String) (row : Rows.Row) : Option Line :=
  if blank row.slice then none else
    some {number := row.number, file, content := .text ["|",payload row.slice]}

def read (source : String) (indent : Nat) (file : Option String)
    (cursor : Rows.Cursor) (out : Array Line) : Rows.Cursor × Array Line :=
  if _h : cursor.byte < source.utf8ByteSize then
    let row := cursor.row source
    if inside row.slice indent then
      let next := match member file row with | none => out | some line => out.push line
      read source indent file row.after next
    else (cursor,out)
  else (cursor,out)
termination_by source.utf8ByteSize - cursor.byte
decreasing_by
  have := Rows.lineEnd_ge source cursor.byte
  simp only [row,Rows.Cursor.row,Rows.Row.after]
  omega

/-- Mark unescaped instruction rows once at template definition time. -/
def literalRows (rows : Array String) : Std.HashSet Nat := Id.run do
  let mut found := {}
  let mut start : Option Nat := none
  for i in [:rows.size] do
    let row := rows[i]!.toSubstring
    if start.any (inside row) then
      if !blank row && row.trimLeft.front != '|' then found := found.insert i
      continue
    start := if header row then some (width row) else none
  return found

abbrev Literals (rows : Array String) := {indices : Std.HashSet Nat // indices = literalRows rows}

end Vive.Source.AssemblyText
