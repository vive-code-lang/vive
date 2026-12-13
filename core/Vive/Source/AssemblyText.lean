-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Line
import Vive.Source.AssemblyRoles
import Vive.Source.Rows.Indented
import Vive.Surface.Frame.Family.Directive

/-! Literal rows share the ordinary GNU template and operand checks.
    An explicit pipe keeps the author's template spelling. -/
namespace Vive.Source.AssemblyText
open Vive.Surface.Lexer (ascii)

@[inline] def width (row : Substring) := row.trimLeft.startPos.byteIdx - row.startPos.byteIdx

@[inline] def blank (row : Substring) :=
  let head := row.trimLeft
  head.isEmpty || head.front == '#'

@[inline] def inside (row : Substring) (indent : Nat) := width row > indent || blank row

/-- GNU AArch64 takes braces in register lists literally. Targets with
    dialect alternatives need an escape for each literal brace. -/
def quoteBraces (body : Array Line) : Bool :=
  let target := body.findSomeRev? fun line => match line.words with
    | "target" :: arch :: _ => some arch
    | _ => none
  target != some "aarch64" && target != some "__aarch64__"

/-- Named operands, their one-letter modifiers and unique labels survive.
    GNU template punctuation and register percent signs are otherwise literal.
    Split the original UTF-8 text only at ASCII escapes. -/
private def quote (braces : Bool) (s : String) : String :=
  scan 0 0 ""
where
  placeholder (i : String.Pos) :=
    let c := s.get i
    c == '[' || c == '=' || (c.isAlpha && s.get (s.next i) == '[')
  scan (i start : Nat) (out : String) : String :=
    if h : i < s.utf8ByteSize then
      let c := s.getUtf8Byte i h
      let escape := (c == ascii '%' && !placeholder ⟨i+1⟩) ||
        (braces && (c == ascii '{' || c == ascii '}'))
      if escape then scan (i+1) i ((out ++ s.extract ⟨start⟩ ⟨i⟩).push '%')
      else scan (i+1) start out
    else if out.isEmpty then s else out ++ s.extract ⟨start⟩ s.endPos
  termination_by s.utf8ByteSize - i

/-- The CR in a CRLF line ending is outside the instruction template. -/
@[inline] def text (row : Substring) : String :=
  let s := row.trimLeft
  (if (s.takeRight 1).front == '\r' then s.dropRight 1 else s).toString

@[inline] def payload (roles : Roles) (braces : Bool) (row : Substring) :=
  let s := row.trimLeft
  if s.front == '|' then text (s.drop 1) else quote braces (rename roles (text s))

@[inline] def member (roles : Roles) (braces : Bool) (file : Option String) (row : Rows.Row) : Option Line :=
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
decreasing_by exact cursor.progress _h

/-- Use the current target for the entire indented block. -/
def read (roles : Roles) (source : String) (indent : Nat) (file : Option String)
    (cursor : Rows.Cursor) (out : Array Line) : Rows.Cursor × Array Line :=
  readRows roles (quoteBraces out) source indent file cursor out

/-- A writable role declares its clobber at the instruction header. -/
def Roles.start (roles : Roles) (file : Option String) (number : Nat) (out : Array Line) : Array Line :=
  if roles.clobbers.isEmpty then out
  else out.push {number, file, content := .text ("clobber" :: roles.clobbers.toList)}

inductive RowKind where
  | instruction | call | selector

/-- Only source selections and calls open a group among literal instructions. -/
@[inline] def kind (row : Substring) : RowKind :=
  let head := row.trimLeft
  let first := RowHead.firstByte head
  if first == ascii 's' && Surface.Frame.FamilyDirective.control head then .selector
  else if first == ascii 'e' && Surface.Frame.FamilyDirective.invokes row then .call
  else .instruction

def usesSource (row : Substring) := !(kind row matches .instruction)

def selectorDepth (row : Substring) (depth : Nat) :=
  if depth != 0 || usesSource row then Rows.nesting row depth else 0

structure TemplateRows where
  instructions : Std.HashSet Nat := {}
  operands : Std.HashSet Nat := {}

/-- Classify literal instructions and continued operands before substituting
    any names. Literal punctuation cannot open a source group. -/
def templateRows (rows : Array String) : TemplateRows := Id.run do
  let mut found : TemplateRows := {}
  let mut start : Option Nat := none
  let mut depth := 0
  for row in rows, i in [:rows.size] do
    let row := row.toSubstring
    if depth != 0 then
      found := {found with operands := found.operands.insert i}
      depth := Rows.nesting row depth
      continue
    let left := row.trimLeft
    let nested := start.any (inside row)
    if !nested then start := none
    if left.front == '|' then
      if (left.drop 1).front != '>' then found := {found with instructions := found.instructions.insert i}
    else if nested then
      if !blank row then found := {found with instructions := found.instructions.insert i}
      depth := selectorDepth row 0
    else match header? row with
    | none => depth := Rows.nesting row 0
    | some fields =>
      if !fields.isEmpty then found := {found with instructions := found.instructions.insert i}
      start := some (width row)
  return found

def literalRows (rows : Array String) := (templateRows rows).instructions

def TemplateRows.contains (rows : TemplateRows) (i : Nat) := rows.instructions.contains i

abbrev Literals (rows : Array String) := {sites : TemplateRows // sites = templateRows rows}

end Vive.Source.AssemblyText
