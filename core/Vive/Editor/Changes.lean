-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Lsp.TextSync
import Lean.Data.Lsp.Utf16
import Vive.Source.Rows

namespace Vive.Editor

open Lean (FileMap)
open Lean.Lsp (Position TextDocumentContentChangeEvent)

/-- The editor uses the compiler's streaming LF reader. Lean's FileMap
    stores the start of each line and a final byte position at EOF. -/
def Document.nextLine (row : Vive.Source.Rows.Row) : Option String.Pos :=
  if row.slice.stopPos < row.slice.str.endPos then some ⟨row.after.byte⟩ else none

def Document.fileMap (text : String) : FileMap :=
  let starts := Vive.Source.Rows.collectWith text Document.nextLine {} #[0]
  {source := text, positions := starts.push text.endPos}

/-- Walk UTF-16 units directly in the original UTF-8 string. The
    second unit of a surrogate pair advances to the same byte
    boundary as the first. -/
def Document.advance (text : String) (pos : String.Pos) : Nat → String.Pos
  | 0 => pos
  | 1 => text.next pos
  | n+2 =>
    let next := text.next pos
    if (text.get pos).utf16Size == 1 then Document.advance text next (n+1)
    else Document.advance text next n

def Document.offset (map : FileMap) (p : Position) : String.Pos :=
  let start := map.positions[p.line]?.getD (map.positions.back?.getD 0)
  Document.advance map.source start p.character

/-- Apply a client edit to the current file map. As in Lean's LSP
    server, each replacement normalizes its own CRLF line endings. -/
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
