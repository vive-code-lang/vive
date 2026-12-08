-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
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

/-- Offsets within one substituted argument. Grouped and indexed arguments
    can mix private and authored symbols with identical spellings. -/
abbrev LocalMarks := List (Nat × Nat)
abbrev LocalKeys := List (String × LocalMarks)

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
  caller : Std.HashMap String String := {}
  deriving Inhabited

def RowOrigin.column (origin : RowOrigin) (col : Nat) :=
  origin.changes.foldl (fun offset edit => edit.original offset) (col - 1) + 1

/-- The replacement identifies the exact width of the registered private
    root. A lexical word may continue into an adjacent literal suffix. -/
def LocalRow.width? (scope : LocalRow) (changes : List Replacement) (off : Nat) : Option Nat :=
  match changes with
  | [] => none
  | e :: rest =>
    if off < e.start then scope.width? rest off
    else if off < e.start + e.inserted then
      let first := rest.foldl (fun pos edit => edit.original pos) e.start
      let key := (scope.source.drop first).take e.removed
      scope.keys.findSome? fun (name,marks) =>
        if key == name || key == "{" ++ name ++ "}" then marks.lookup (off-e.start) else none
    else scope.width? rest (e.original off)

def RowOrigin.privateWidth? (o : RowOrigin) (col : Nat) (text : String) : Option Nat := do
  let row ← o.fragment
  guard (text.startsWith privateStem)
  let width ← row.width? o.changes (col-1)
  guard (width == text.length || (privateStem.length < width && width < text.length &&
    (text.toSubstring.drop width).all fun c => c.isAlphanum || c == '_'))
  return width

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

/-- Forms emitted by the Surface parser, the Core checker and the
    Core declaration reader respectively. -/
inductive Address where
  | token (column : Nat)
  | row
  | declaration

def render (file : Option String) (line : Nat) (at_ : Address) (text : String) :=
  let path := file.getD "<source>"
  match at_ with
  | .token col => s!"{path}:{line}:{col}: {text}"
  | .row => s!"{path}:{line}: {text}"
  | .declaration => ((file.map (· ++ ": ")).getD "") ++ s!"line {line}: {text}"

/-- Consume a decimal field up to its separator. In particular, a
    colon in the path or in the reason stays in its original field. -/
def digits : Nat → List Char → Option (Nat × List Char)
  | n, ':' :: rest => some (n,rest)
  | n, ch :: rest =>
    if ch.isDigit then digits (10*n + (ch.toNat - '0'.toNat)) rest else none
  | _, [] => none

def number (input : List Char) : Option (Nat × List Char) := do
  guard (input.head?.any Char.isDigit)
  digits 0 input

def coordinates (input : List Char) : Option (Nat × Address × String) := do
  let (n,rest) ← number input
  if let ' ' :: text := rest then return (n,.row,text.asString)
  let (col,' ' :: text) ← number rest | none
  return (n,.token col,text.asString)

def declaration (input : List Char) : Option (Nat × Address × String) := do
  let 'l' :: 'i' :: 'n' :: 'e' :: ' ' :: rest := input | none
  let (n,' ' :: text) ← number rest | none
  return (n,.declaration,text.asString)

def read (file : Option String) (message : String) : Option (Nat × Address × String) :=
  let path := (file.getD "<source>").toList
  let input := message.toList
  if input.take path.length == path then
    match input.drop path.length with
    | ':' :: ' ' :: rest => declaration rest
    | ':' :: rest => coordinates rest
    | _ => none
  else if file.isNone then declaration input
  else none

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
