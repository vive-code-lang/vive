-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Encoding
import Vive.Surface.Token

-- Keep the existing public Authoring.Document names while making their text
-- index available without importing Driver, Program or Package.
namespace Vive.Surface.Authoring

open Vive.Source.Encoding (Offset Wide)

/-- Line starts count Unicode scalars. Multibyte characters supply
    the corrections needed to slice the original UTF-8 text. -/
structure Document where
  text : String
  starts : Array Nat
  wide : Array Wide
  deriving Inhabited

def Document.ofString (text : String) : Document :=
  let (starts,wide) := Source.Encoding.index text Offset.scalar
  {text,starts,wide}

def Document.byteOffset (d : Document) (index : Nat) : String.Pos :=
  ⟨(Source.Encoding.locate d.wide Offset.scalar index).byte⟩

def Document.atSite (d : Document) (s : Site) : String.Pos :=
  d.byteOffset (d.starts[s.line-1]! + s.column-1)

def Document.slice (d : Document) (range : Prod Token Token) : String :=
  d.text.extract (d.atSite range.1.toSite) ((d.atSite range.2.toSite) + range.2.text)

def Document.characterLength (d : Document) : Nat := d.text.length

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
