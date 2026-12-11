-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Line
import Vive.Source.AssemblyRoles
import Vive.Source.Rows

/-! Literal rows share the ordinary GNU template and operand checks.
    An explicit pipe keeps the author's template spelling. -/
namespace Vive.Source.AssemblyText

def header (row : Substring) : Bool :=
  match row.trimLeft.dropPrefix? "instructions".toSubstring with
  | none => false
  | some rest => rest.trimLeft.isEmpty || rest.trimLeft.front == '#' || namedHeader row

def width (row : Substring) := row.trimLeft.startPos.byteIdx - row.startPos.byteIdx

def blank (row : Substring) := row.trimLeft.isEmpty || row.trimLeft.front == '#'

def inside (row : Substring) (indent : Nat) := blank row || width row > indent

/-- GNU AArch64 takes braces in register lists literally. Targets with
    dialect alternatives need an escape for each literal brace. -/
def quoteBraces (body : Array Line) : Bool :=
  let target := body.findSomeRev? fun line => match line.words with
    | "target" :: arch :: _ => some arch
    | _ => none
  target != some "aarch64" && target != some "__aarch64__"

/-- Named operands, their one-letter modifiers and unique labels survive.
    GNU template punctuation and register percent signs are otherwise literal. -/
private def quote (braces : Bool) : List Char → List Char
  | [] => []
  | '%' :: tail =>
    let placeholder := match tail with
      | '[' :: _ | '=' :: _ => true
      | c :: '[' :: _ => c.isAlpha
      | _ => false
    if placeholder then '%' :: quote braces tail else '%' :: '%' :: quote braces tail
  | c :: tail =>
    if braces && (c == '{' || c == '}') then '%' :: c :: quote braces tail else c :: quote braces tail

def payload (roles : Roles) (braces : Bool) (row : Substring) :=
  let s := row.trimLeft
  if s.front == '|' then (s.drop 1).trimLeft.toString else String.mk (quote braces (rename roles s.toString.toList))

def member (roles : Roles) (braces : Bool) (file : Option String) (row : Rows.Row) : Option Line :=
  if blank row.slice then none else
    some {number := row.number, file, content := .text ["|",payload roles braces row.slice]}

def readRows (roles : Roles) (braces : Bool) (source : String) (indent : Nat) (file : Option String)
    (cursor : Rows.Cursor) (out : Array Line) : Rows.Cursor × Array Line :=
  if _h : cursor.byte < source.utf8ByteSize then
    let row := cursor.row source
    if inside row.slice indent then
      let next := match member roles braces file row with | none => out | some line => out.push line
      readRows roles braces source indent file row.after next
    else (cursor,out)
  else (cursor,out)
termination_by source.utf8ByteSize - cursor.byte
decreasing_by
  have := Rows.lineEnd_ge source cursor.byte
  simp only [row,Rows.Cursor.row,Rows.Row.after]
  omega

/-- Use the current target for the entire indented block. -/
def read (roles : Roles) (source : String) (indent : Nat) (file : Option String)
    (cursor : Rows.Cursor) (out : Array Line) : Rows.Cursor × Array Line :=
  readRows roles (quoteBraces out) source indent file cursor out

/-- A writable role declares its clobber at the instruction header. -/
def Roles.start (roles : Roles) (file : Option String) (number : Nat) (out : Array Line) : Array Line :=
  if roles.clobbers.isEmpty then out
  else out.push {number, file, content := .text ("clobber" :: roles.clobbers.toList)}

/-- Mark unescaped instruction rows once at template definition time. -/
def literalRows (rows : Array String) : Std.HashSet Nat := Id.run do
  let mut found := {}
  let mut start : Option Nat := none
  for i in [:rows.size] do
    let row := rows[i]!.toSubstring
    if start.any (inside row) then
      if !blank row && row.trimLeft.front != '|' then found := found.insert i
      continue
    if namedHeader row then found := found.insert i
    start := if header row then some (width row) else none
  return found

abbrev Literals (rows : Array String) := {indices : Std.HashSet Nat // indices = literalRows rows}

end Vive.Source.AssemblyText
