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

def Document.ofString (text : String) : Document := Id.run do
  let unicode := text.length != text.utf8ByteSize
  let mut starts := #[0]
  let mut utf8 : Array String.Pos := if unicode then #[0] else #[]
  let mut pos : String.Pos := 0
  let mut index := 0
  while !text.atEnd pos do
    let c := text.get pos
    pos := text.next pos
    index := index+1
    if unicode then utf8 := utf8.push pos
    if c == '\n' then starts := starts.push index
  return {text,starts,utf8}

def Document.atSite (d : Document) (s : Site) : String.Pos :=
  let index := d.starts[s.line-1]! + s.column-1
  if d.utf8.isEmpty then {byteIdx := index} else d.utf8[index]!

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
  let position := fun index => if d.utf8.isEmpty then ({byteIdx := index} : String.Pos) else d.utf8[index]!
  d.text.extract (position first) (position stop)

end Vive.Surface.Authoring
