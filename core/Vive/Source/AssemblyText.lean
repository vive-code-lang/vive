-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Line
import Vive.Source.AssemblyRoles
import Vive.Source.Rows.Indented
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.Qualifier

/-! Literal rows share the ordinary GNU template and operand checks.
    An explicit pipe keeps the author's template spelling. -/
namespace Vive.Source.AssemblyText
open Rows (blank)
open Vive.Surface.Lexer (ascii)
open Vive.Surface.Frame.Substitution (Qualifier previousToken? labelAt)

@[inline] def width (row : Substring) := row.trimLeft.startPos.byteIdx - row.startPos.byteIdx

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

/-- Only source selectors and calls continue inside an instruction block. -/
structure Clause where
  margin : Nat
  depth : Nat := 0

@[inline] def Clause.advance? (s : Clause) (row : Substring) : Option Clause :=
  if s.depth != 0 || inside row s.margin then some {s with depth := selectorDepth row s.depth}
  else none

/-- Inside a declaration the caller can supply a literal block to a
    fragment. The word `instructions` alone can also be a source binder. -/
def nativeHead (left : Substring) : Bool :=
  (RowHead.after? left "asm").any fun rest =>
    Surface.Frame.FamilyDirective.starts rest "fn" || Surface.Frame.FamilyDirective.starts rest "proc" ||
    Surface.Frame.FamilyDirective.starts rest "fragment"

inductive Scope where
  | source (depth : Nat)
  | assembly (clause : Clause)

@[inline] def Scope.enter (row : Substring) : Scope :=
  let first := Text.scan row.str (fun c => c.isWhitespace && c != '\n') row.startPos.byteIdx
  if first >= row.stopPos.byteIdx then .source 0 else
  let byte := Surface.Lexer.byteAt row.str first
  if byte == ascii '|' then .source 0
  else
    let depth := Rows.nesting row 0
    if byte == ascii 'a' && Surface.Lexer.byteAt row.str (first+2) == ascii 'm' && nativeHead {row with startPos := ⟨first⟩} then
      .assembly ⟨first - row.startPos.byteIdx,depth⟩
    else if depth == 0 then .source 0 else .source depth

def Scope.start (asm : Bool) := if asm then Scope.assembly ⟨0,0⟩ else .source 0

@[inline] def Scope.depth : Scope → Nat
  | .source d => d
  | .assembly clause => clause.depth

def Scope.next (s : Scope) (row : Substring) : Scope :=
  match s with
  | .source 0 => .enter row
  | .source d => .source (Rows.nesting row d)
  | .assembly clause =>
    match clause.advance? row with
    | some next => .assembly next
    | none => .enter row

structure TemplateRows where
  clauses : Std.HashSet Nat := {}
  instructions : Std.HashSet Nat := {}
  operands : Std.HashMap Nat Qualifier := {}
  labels : Std.HashMap Nat Nat := {}

/-- Classify literal instructions and continued operands before substituting
    any names. Literal punctuation cannot open a source group. -/
def templateRows (rows : Array String) (asm := false) : TemplateRows := Id.run do
  let mut found : TemplateRows := {}
  let mut start : Option Nat := none
  let inherited := asm && !rows[0]?.any (fun s => nativeHead s.toSubstring.trimLeft)
  let mut scope := Scope.start inherited
  for row in rows, i in [:rows.size] do
    let row := row.toSubstring
    let inAssembly := scope matches .assembly _
    let continued := scope.depth != 0
    scope := scope.next row
    if continued then
      let previous := if blank row then none else previousToken? rows i
      found := {found with operands := found.operands.insert i (Qualifier.previous previous)}
      if labelAt row.str 0 then
        if let some (k,t) := previous then
          let remaining := (rows[k]!.toSubstring.drop (t.column-1)).bsize
          found := {found with labels := found.labels.insert k remaining}
      continue
    let left := row.trimLeft
    let nested := start.any (inside row)
    if !nested then start := none
    if inAssembly && !nested && left.front != '|' then
      let head := (left.takeWhile fun c => !c.isWhitespace).toString
      if head == "end" || ((scope matches .assembly _) &&
          (head matches "target" | "operand" | "clobber" | "instructions")) then
        found := {found with clauses := found.clauses.insert i}
    if RowHead.firstByte left == ascii '|' then
      if (left.drop 1).front != '>' then found := {found with instructions := found.instructions.insert i}
    else if nested then
      if !blank row && !(kind row matches .call) then found := {found with instructions := found.instructions.insert i}
    else if scope matches .assembly _ then
      if let some fields := header? left then
        if !fields.isEmpty then found := {found with instructions := found.instructions.insert i}
        start := some (left.startPos.byteIdx - row.startPos.byteIdx)
  return found

def TemplateRows.contains (rows : TemplateRows) (i : Nat) := rows.instructions.contains i

/-- An imported template may never be instantiated. Cache its row
    classifications when the first expansion requests them. -/
structure Literals (rows : Array String) (asm : Bool := false) where
  cache : Thunk TemplateRows
  exact : cache = ⟨fun _ => templateRows rows asm⟩

def Literals.forMode (s : Literals rows before) (asm : Bool) : Literals rows asm :=
  if h : before = asm then h ▸ s else ⟨_,rfl⟩

@[inline] def Literals.val (s : Literals rows asm) := s.cache.get

theorem Literals.property (s : Literals rows asm) : s.val = templateRows rows asm := by
  rw [val,s.exact]
  rfl

end Vive.Source.AssemblyText
