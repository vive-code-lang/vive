-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Point

/-! Recover both compiler and client positions from byte boundaries. -/
namespace ViveProofs.Diagnostics.Editor.Position
open Vive.Editor
open Vive.Source.Encoding (Offset Wide)
open ViveProofs.Text (width)
open Text.Coordinates (lines count advance partition)
open Grammar.Lexer (SingleLine)

private theorem bounds (h : q ∈ lines id p xs) : p.byte < q.byte ∧ q.byte ≤ p.byte + width xs := by
  induction xs generalizing p with
  | nil => contradiction
  | cons c cs ih =>
    have next := c.utf8Size_pos
    have tail_ (m : q ∈ lines id (Wide.mk p c).after cs) :
        p.byte < q.byte ∧ q.byte ≤ p.byte + width (c::cs) := by
      have := ih m
      simp only [Wide.after,Text.width_cons] at *
      omega
    rw [lines] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|mem
      · simp only [id,Wide.after,Text.width_cons];omega
      · exact tail_ mem
    · exact tail_ h

private theorem rank (copy : text.toList = xs ++ ys) :
    let ps := (Document.fileMap text).positions
    min (Vive.Analysis.partitionPoint ps (·.byte ≤ width xs) - 1) (ps.size-2) = xs.count '\n' := by
  let ps := (Document.fileMap text).positions
  let earlier := default :: lines id default xs
  let later := lines id (count xs) ys
  let eof := count text.toList
  let f := fun p : Offset => decide (p.byte ≤ width xs)
  have ordered : ps.toList = earlier ++ later ++ [eof] := by
    unfold ps earlier later eof
    rw [fileMap,indexed,copy,lines_append,Text.Coordinates.advance_zero]
    rfl
  have len : earlier.length = xs.count '\n' + 1 := by simp [earlier,length]
  have size : ps.size = earlier.length + later.length + 1 := by
    rw [Array.size_eq_length_toList,ordered,List.length_append,List.length_append]
    rfl
  have left : ∀ p ∈ earlier, f p := by
    intro p mem
    simp only [f,decide_eq_true_eq]
    rcases List.mem_cons.mp mem with rfl|h
    · exact Nat.zero_le _
    · simpa [show (default : Offset).byte = 0 from rfl] using (bounds h).2
  change min (Vive.Analysis.partitionPoint ps f-1) (ps.size-2) = _
  by_cases end_ : ys = []
  · have empty : later = [] := by simp [later,end_,lines]
    have yes : f eof := by simp only [f,eof,copy,end_,count,List.append_nil,decide_eq_true_eq,Nat.le_refl]
    have cut : Vive.Analysis.partitionPoint ps f = (earlier ++ [eof]).length :=
      partition (tail := []) (by simpa [empty] using ordered)
        (List.forall_mem_append.mpr ⟨left,by simpa⟩) (by simp)
    rw [cut,size,empty,List.length_append,len]
    simp
  · have right : ∀ p ∈ later ++ [eof], ¬f p := by
      intro p mem
      simp only [f,decide_eq_true_eq,Nat.not_le]
      rcases List.mem_append.mp mem with h | h
      · exact (bounds h).1
      · rw [List.mem_singleton.mp h]
        simp only [eof,copy,count,Text.width_append]
        exact Nat.lt_add_of_pos_right (Text.width_pos end_)
    rw [List.append_assoc] at ordered
    rw [partition ordered left right,size,len]
    omega

private theorem relative (f : Offset → Nat) (start : Boundary rows) (single : SingleLine line)
    (copy : text.toList = rows ++ line ++ rest) :
    (Document.fileMap text).relative ⟨width (rows ++ line)⟩ f =
      (rows.count '\n', f (count (rows ++ line)) - f (count rows)) := by
  have plain : '\n' ∉ line := by intro h;exact single _ h rfl
  have zero : line.count '\n' = 0 := List.count_eq_zero.mpr plain
  have end_ := atBoundary .byte copy
  have idx := rank copy
  simp only [List.count_append,zero,Nat.add_zero] at idx
  rw [List.append_assoc] at copy
  unfold count at end_
  simp only [FileMap.relative,idx,end_,lineOrigin start copy,count]

theorem positioned (copy : text.toList = xs ++ ys) :
    (Document.fileMap text).position ⟨width xs⟩ = point xs := by
  obtain ⟨rows,line,start,single,rfl⟩ := parts xs
  rw [FileMap.position,relative _ start single copy,row_point start single]
  simp [count,Nat.add_sub_cancel_left]

theorem sited (start : Boundary rows) (single : SingleLine line) (copy : text.toList = rows ++ line ++ rest) :
    (Document.fileMap text).site ⟨width (rows ++ line)⟩ =
      Vive.Surface.Site.atPosition (rows.count '\n'+1) (line.length+1) := by
  rw [FileMap.site,relative _ start single copy]
  simp [count,Nat.add_sub_cancel_left]

end ViveProofs.Diagnostics.Editor.Position
