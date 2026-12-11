-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Frame.LocatedMessage
import Vive.Surface.Frame.Family.Private

namespace Vive.Surface.Frame

/-- A replacement in the coordinates of the line immediately before
    the edit. Offsets and lengths count Unicode characters. -/
structure Replacement where
  start : Nat
  removed : Nat
  inserted : Nat

def Replacement.original (edit : Replacement) (offset : Nat) : Nat :=
  if offset < edit.start then offset
  else if offset < edit.start + edit.inserted then edit.start
  else offset - edit.inserted + edit.removed

/-- A member uses the authored spelling. Before a colon, the parser
    chooses between a private declaration and a callee's label. -/
inductive LocalUse where
  | place
  | member (name : String)
  | label (name : String)

structure LocalMark where
  width : Nat
  use : LocalUse := .place

abbrev LocalMarks := List (Nat × LocalMark)

/-- A forwarded expression carries its marks. Only a fresh local can
    introduce a literal member with its own name. -/
structure LocalKey where
  marks : LocalMarks
  declared : Bool := false

abbrev LocalKeys := Std.HashMap String LocalKey
abbrev Substitution.Bindings := Std.HashMap String String

/-- An interpolation first tries the braced key, then the bare name. -/
def LocalKeys.find? (keys : LocalKeys) (key : String) : Option LocalKey :=
  keys[key]? <|> do
    let name := Family.unbraced key
    guard (key == "{" ++ name ++ "}")
    keys[name]?

structure LocalRow where
  source : String
  keys : LocalKeys

/-- The template owning a generated row. Replaying replacements in
    reverse order recovers the authored column of each token. -/
structure RowOrigin where
  number : Nat
  file : Option String := none
  changes : List Replacement := []
  fragment : Option LocalRow := none
  caller : Substitution.Bindings := {}
  privateRoots : PrivateRoots := .pure {}
  deriving Inhabited

def RowOrigin.column (origin : RowOrigin) (col : Nat) :=
  origin.changes.foldl (fun offset edit => edit.original offset) (col - 1) + 1

/-- A single colon marks a name. A code qualifier or initializer
    marker belongs to the surrounding expression. -/
def Substitution.labelAt (s : String) (i : String.Pos) : Bool :=
  if _h : i.byteIdx < s.utf8ByteSize then
    let c := s.get i
    if c == ':' then
      let next := s.get (s.next i)
      !(next == ':') && !(next == '=')
    else if c.isWhitespace then labelAt s (s.next i)
    else false
  else false
termination_by s.utf8ByteSize-i.byteIdx
decreasing_by exact Nat.sub_lt_sub_left _h (s.lt_next i)

/-- A member follows a single dot or paired colons. A double dot
    introduces a range or forwarded inputs. -/
private def selected (s : String) (i : String.Pos) : Bool :=
  if _h : i = 0 then false else
    let j := s.prev i
    let c := s.get j
    if c.isWhitespace then selected s j
    else if c == '.' then j == 0 || s.get (s.prev j) != '.'
    else c == ':' && j != 0 && s.get (s.prev j) == ':'
termination_by i.byteIdx
decreasing_by exact s.prev_lt_of_pos i _h

/-- Only the declaring fragment can tag a bare private selector.
    A passed field expression keeps a tag it already acquired. -/
def LocalRow.annotate (scope : LocalRow) (suffix key : String) (declared : Bool) (mark : LocalMark) : LocalMark :=
  if !declared || key.front == '{' || suffix.get ⟨key.utf8ByteSize⟩ == '{' then mark
  else if selected scope.source ⟨scope.source.utf8ByteSize - suffix.utf8ByteSize⟩ then
    {mark with use := .member key}
  else if Substitution.labelAt suffix ⟨key.utf8ByteSize⟩ then
    {mark with use := .label key}
  else mark

/-- The replacement identifies the exact width of the registered private
    root. A lexical word may continue into an adjacent literal suffix. -/
def LocalRow.mark? (scope : LocalRow) (changes : List Replacement) (off : Nat) : Option LocalMark :=
  match changes with
  | [] => none
  | e :: rest =>
    if off < e.start then scope.mark? rest off
    else if off < e.start + e.inserted then
      let first := rest.foldl (fun pos edit => edit.original pos) e.start
      let suffix := scope.source.drop first
      let key := suffix.take e.removed
      (scope.keys.find? key).bind fun entry =>
        (entry.marks.lookup (off-e.start)).map (scope.annotate suffix key entry.declared)
    else scope.mark? rest (e.original off)

def RowOrigin.privateMark? (o : RowOrigin) (col : Nat) (text : String) : Option LocalMark := do
  let row ← o.fragment
  guard (text.startsWith privateStem)
  let mark ← row.mark? o.changes (col-1)
  let width := mark.width
  guard (width == text.length || (privateStem.length < width && width < text.length &&
    (text.toSubstring.drop width).all fun c => c.isAlphanum || c == '_'))
  return mark

structure ExpandedRow where
  text : String
  origin : RowOrigin
  deriving Inhabited

/-- Record the change of width while adding the replacement to the row. -/
def ExpandedRow.replace (row : ExpandedRow) (removed : Nat) (text : String) : ExpandedRow :=
  let edit := {start := row.text.length, removed, inserted := text.length : Replacement}
  ⟨row.text ++ text, {row.origin with changes := edit :: row.origin.changes}⟩

structure Expansion where
  source : String
  sites : Array RowOrigin
  /-- Filename that can identify a locally defined family. Supplied templates
      cannot assert this provenance by choosing the same diagnostic filename. -/
  localFamilyFile : Option String := none

def Expansion.pack (rows : Array ExpandedRow) : Expansion :=
  {source := String.intercalate "\n" ((rows.map (·.text)).toList), sites := rows.map (·.origin)}

def Expansion.site? (e : Expansion) : Nat → Option RowOrigin
  | 0 => none
  | n + 1 => e.sites[n]?

def Expansion.locate (e : Expansion) (line : Vive.Source.Line) : Vive.Source.Line :=
  match e.site? line.number with
  | none => line
  | some site =>
    {line with file := site.file <|> line.file, number := site.number, column := site.column line.column}

namespace LocatedMessage

def Address.locate (site : RowOrigin) : Address → Address
  | .token col => .token (site.column col)
  | addr => addr

/-- Remap the primary diagnostic while preserving its category, reason
    and any additional detail. Only the current input file participates. -/
def locate (site? : Nat → Option RowOrigin) (file : Option String) (message : String) :=
  match read file message with
  | some (line,addr,text) =>
    match site? line with
    | some site => render (site.file <|> file) site.number (addr.locate site) text
    | none => message
  | none => message

end LocatedMessage

def Expansion.locateError (e : Expansion) (file : Option String) :=
  LocatedMessage.locate e.site? file

end Vive.Surface.Frame
