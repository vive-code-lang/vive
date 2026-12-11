-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Lsp.TextSync
import Vive.Source.Encoding
import Vive.Surface.Token

/-! A source snapshot and its index travel together through client
    edits. Each line origin has byte, scalar and UTF-16 coordinates. -/
namespace Vive.Editor

open Lean.Lsp (Position TextDocumentContentChangeEvent)
open Vive.Source.Encoding (Offset Wide locate)

def FileMap.index (text : String) : Array Offset × Array Wide :=
  let (starts,wide) := Source.Encoding.index text id
  (starts.push (locate wide Offset.byte text.utf8ByteSize),wide)

/-- The last entry is the EOF sentinel, including for an empty file
    and for a file whose final line starts at EOF. -/
structure FileMap where
  source : String
  positions : Array Offset
  wide : Array Wide
  indexed : (positions,wide) = FileMap.index source

def Document.fileMap (text : String) : FileMap :=
  let entries := FileMap.index text
  ⟨text,entries.1,entries.2,rfl⟩

instance : Inhabited FileMap := ⟨Document.fileMap ""⟩

def FileMap.origin (map : FileMap) (line : Nat) : Offset :=
  map.positions[line]?.getD (map.positions.back?.getD default)

/-- Lexer sites count scalars from one. -/
@[inline] def FileMap.atScalar (map : FileMap) (line column : Nat) : Offset :=
  locate map.wide Offset.scalar ((map.origin (line-1)).scalar + (column-1))

/-- LSP positions count UTF-16 units from zero. -/
def Document.offset (map : FileMap) (p : Position) : String.Pos :=
  let start := map.origin p.line
  if map.wide.isEmpty then ⟨start.byte + p.character⟩
  else ⟨(locate map.wide Offset.utf16 (start.utf16 + p.character)).byte⟩

@[inline] def FileMap.relative (map : FileMap) (pos : String.Pos) (measure : Offset → Nat) : Nat × Nat :=
  let rank := Analysis.partitionPoint map.positions (·.byte ≤ pos.byteIdx)
  -- EOF belongs to the last line, even when that line is empty.
  let line := min (rank-1) (map.positions.size-2)
  let point := locate map.wide Offset.byte pos.byteIdx
  (line,measure point - measure (map.origin line))

def FileMap.position (map : FileMap) (byte : String.Pos) : Position :=
  let (line,column) := map.relative byte Offset.utf16
  ⟨line,column⟩

def FileMap.site (map : FileMap) (byte : String.Pos) : Surface.Site :=
  let (line,column) := map.relative byte Offset.scalar
  .atPosition (line+1) (column+1)

/-- Each replacement normalizes its own CRLF line endings. -/
def Document.applyChange (map : FileMap) : TextDocumentContentChangeEvent → FileMap
  | .rangeChange range text =>
    let source := map.source
    let first := source.extract 0 (Document.offset map range.start)
    let last := source.extract (Document.offset map range.end) source.endPos
    Document.fileMap (first ++ text.crlfToLf ++ last)
  | .fullChange text => Document.fileMap text.crlfToLf

def Document.applyChanges (changes : Array TextDocumentContentChangeEvent) (map : FileMap) :=
  changes.foldl Document.applyChange map

end Vive.Editor
