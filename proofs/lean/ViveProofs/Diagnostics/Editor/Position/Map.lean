-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Document
import ViveProofs.Text.Coordinates.Lookup

/-! Each file index contains the offsets immediately after each LF
    and a final entry at EOF. Reusing it preserves the parsed snapshot. -/
namespace ViveProofs.Diagnostics.Editor.Position
open Vive.Editor
open Vive.Source.Encoding (Offset locate)
open Text.Coordinates (count lines)

export Vive.Source.Encoding (units)
export Text.Coordinates (width16 width16_nil width16_cons width16_append)

def indexed (text : String) := (default :: lines id default text.toList) ++ [count text.toList]

theorem marks (text : String) :
    (Document.fileMap text).wide.toList = Text.Coordinates.marks default text.toList :=
  (Text.Coordinates.indexed text id).2

theorem last (text : String) :
    locate (Document.fileMap text).wide Offset.byte text.utf8ByteSize = count text.toList :=
  Text.Coordinates.boundary .byte (ys := []) (by simpa using marks text)

theorem fileMap (text : String) : (Document.fileMap text).positions.toList = indexed text := by
  have facts := (Text.Coordinates.indexed text id).1
  change ((Vive.Source.Encoding.index text id).1.push
    (locate (Document.fileMap text).wide Offset.byte text.utf8ByteSize)).toList = _
  rw [last,Array.push_toList,facts]
  rfl

theorem coherent (map : FileMap) : map = Document.fileMap map.source := by
  obtain ⟨s,ps,ws,eq⟩ := map
  simp only [Document.fileMap,←eq]

theorem snapshot (path : String) (map : FileMap) :
    Document.ofMap path map = Document.parse path map.source :=
  congrArg (Document.ofMap path) (coherent map)

theorem mapSource (text : String) : (Document.fileMap text).source = text := rfl

theorem doc (path text : String) :
    (Document.parse path text).path = path ∧ (Document.parse path text).map = Document.fileMap text := by
  simp only [Document.parse,Document.ofMap,Id.run,pure,bind,Id.instMonad]
  split <;> exact ⟨rfl,rfl⟩

theorem source (path text : String) : (Document.parse path text).map.source = text := by rw [(doc ..).2];rfl

theorem table (path text : String) : (Document.parse path text).map.positions.toList = indexed text := by
  rw [(doc ..).2,fileMap]

end ViveProofs.Diagnostics.Editor.Position
