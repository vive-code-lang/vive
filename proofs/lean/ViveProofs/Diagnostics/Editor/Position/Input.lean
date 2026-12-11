-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Divide
import Lean.Data.Lsp.Utf16

/-! Incoming UTF-16 offsets at every scalar boundary map to the exact byte position. -/
namespace ViveProofs.Diagnostics.Editor.Position
open Vive.Editor
open Vive.Source.Encoding (Offset locate)
open ViveProofs.Text (width)
open Text.Coordinates (count Measure)

theorem size (c : Char) : c.utf16Size.toNat = units c := by
  unfold units Char.utf16Size
  split <;> rfl

theorem atBoundary (m : Measure f) (copy : text.toList = xs ++ ys) :
    locate (Document.fileMap text).wide f (f (count xs)) = count xs :=
  Text.Coordinates.boundary m ((marks text).trans (congrArg _ copy))

private theorem plain_origin (map : FileMap) (empty : map.wide.isEmpty) (line : Nat) :
    (map.origin line).scalar = (map.origin line).utf16 ∧
    (map.origin line).byte = (map.origin line).utf16 := by
  let row := takeUnits lf map.source.toList line
  have copy : map.source.toList = row.left ++ row.right := takeUnits_join ..
  have boundary := atBoundary .scalar copy
  rw [←coherent map,Text.Coordinates.plain empty] at boundary
  have origin : map.origin line = count row.left := by
    rw [coherent map,start_at]
  rw [origin,←boundary]
  exact ⟨rfl,rfl⟩

theorem offset_eq (map : FileMap) (p : Lean.Lsp.Position) :
    Document.offset map p =
      ⟨(locate map.wide Offset.utf16 ((map.origin p.line).utf16 + p.character)).byte⟩ := by
  unfold Document.offset
  split
  · rename_i empty
    simp only [Text.Coordinates.plain empty,(plain_origin map empty p.line).2]
  · rfl

theorem pos_eq (d : Document) (line column : Nat) :
    d.pos line column = ⟨line-1,(d.map.atScalar line column).utf16 - (d.map.origin (line-1)).utf16⟩ := by
  unfold Document.pos
  split
  · rename_i empty
    rw [FileMap.atScalar,Text.Coordinates.plain empty,(plain_origin d.map empty (line-1)).1]
    simp [Nat.add_sub_cancel_left]
  · rfl

theorem offset_in (start : Boundary rows) (source : s.toList = rows ++ line ++ tail) :
    Document.offset (Document.fileMap s) ⟨rows.count '\n',width16 line⟩ = ⟨width (rows ++ line)⟩ := by
  have stop := atBoundary .utf16 source
  rw [List.append_assoc] at source
  simp only [count,width16_append] at stop
  simp only [offset_eq,lineOrigin start source,count,stop]

end ViveProofs.Diagnostics.Editor.Position
