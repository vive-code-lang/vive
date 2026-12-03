-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax

-- Keep the existing public Authoring.Document names while making their text
-- index available without importing Driver, Program or Package.
namespace Vive.Surface.Authoring

/-- Source coordinates count Unicode characters. ASCII uses the character offset directly;
    a Unicode file retains one translation table for all bodies and declarations in the reply. -/
structure Document where
  text : String
  starts : Array Nat
  utf8 : Array String.Pos
  deriving Inhabited

/-- The cursor is a byte offset, and the ordinal counts Unicode scalars.
    Each line starts immediately after its preceding line feed. -/
def Document.index (text : String) (unicode : Bool) (pos : String.Pos) (ordinal : Nat)
    (starts : Array Nat) (utf8 : Array String.Pos) : Document :=
  if h : pos < text.endPos then
    have := Nat.sub_lt_sub_left h (String.lt_next text pos)
    let c := text.get pos
    let pos := text.next pos
    let ordinal := ordinal+1
    let utf8 := if unicode then utf8.push pos else utf8
    let starts := if c == '\n' then starts.push ordinal else starts
    Document.index text unicode pos ordinal starts utf8
  else {text,starts,utf8}
termination_by text.endPos.byteIdx - pos.byteIdx

def Document.ofString (text : String) : Document :=
  let unicode := text.length != text.utf8ByteSize
  Document.index text unicode 0 0 #[0] (if unicode then #[0] else #[])

def Document.byteOffset (d : Document) (index : Nat) : String.Pos :=
  if d.utf8.isEmpty then {byteIdx := index} else d.utf8[index]!

def Document.atSite (d : Document) (s : Site) : String.Pos :=
  d.byteOffset (d.starts[s.line-1]! + s.column-1)

def Document.slice (d : Document) (range : Prod Token Token) : String :=
  d.text.extract (d.atSite range.1.toSite) ((d.atSite range.2.toSite) + range.2.text)

/-- Number of Unicode scalar values, recovered from the existing index. -/
def Document.characterLength (d : Document) : Nat :=
  if d.utf8.isEmpty then d.text.utf8ByteSize else d.utf8.size-1

/-- Checked lexer coordinates must designate an actual character, not EOF or
    a column on a later line. The ordinal does not change its authored site. -/
def Document.characterOffset? (d : Document) (s : Site) : Option Nat := do
  if s.line == 0 || s.column == 0 then failure
  let start <- d.starts[s.line-1]?
  let index := start+s.column-1
  let limit := d.starts[s.line]?.getD d.characterLength
  if index >= limit then failure
  return index

/-- The caller checks ordered character bounds before extracting a raw span. -/
def Document.extractCharacters (d : Document) (first stop : Nat) : String :=
  d.text.extract (d.byteOffset first) (d.byteOffset stop)

end Vive.Surface.Authoring
