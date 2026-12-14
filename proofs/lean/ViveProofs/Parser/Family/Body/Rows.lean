-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Body.Read
import ViveProofs.CoreSyntax.Comments.Rows
import ViveProofs.Text.Trim

/-! Locate each captured member by its authored ordinal. Its width
    in Unicode scalars agrees with the file before both lexical
    block masking and comment adjustment at the template margin. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyBody (padding visible content margin note)
open CoreSyntax.Comments (blanks_eq Input)

namespace Body

private theorem white_width (xs : List Char) :
    Text.width (xs.takeWhile Char.isWhitespace) = (xs.takeWhile Char.isWhitespace).length := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    by_cases white : c.isWhitespace
    · have unit : c.utf8Size = 1 := by
        simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at white
        rcases white with ((rfl | rfl) | rfl) | rfl <;> rfl
      simp [white, unit, ih, Nat.add_comm]
    · simp [white]

theorem padding_eq (row : String) : padding row = (row.toList.takeWhile Char.isWhitespace).length := by
  have all : Text.Suffix row 0 (row.toList ++ []) := by simpa using Text.Suffix.start row
  have stop := all.takeWhile_pos Char.isWhitespace
  simp only [Nat.zero_add] at stop
  change (Substring.takeWhileAux row ⟨Text.width row.toList⟩ Char.isWhitespace ⟨0⟩).byteIdx - 0 = _
  rw [stop, Nat.sub_zero]
  exact white_width row.toList

private theorem padding_pos {row : String} (space : row.front.isWhitespace) : 0 < padding row := by
  rw [padding_eq]
  cases row with
  | mk xs =>
    cases xs with
    | nil => exact False.elim ((by decide : ¬"".front.isWhitespace) space)
    | cons c cs =>
      change c.isWhitespace at space
      simp [space]

theorem positive (h : Body lines first b asm) : 0 < b.indent := by
  obtain ⟨_,cut,⟨⟨_,⟨i,live,u,rfl⟩,width⟩,_⟩,_⟩ := h
  have has := u.ending live
  rw [width]
  have size := live
  rw [Array.size_extract] at size
  obtain ⟨_,inside⟩ := cut.before (first+i) (by omega) (by omega)
  rw [Array.getElem_extract] at has ⊢
  apply padding_pos
  simp only [content,Bool.and_eq_true,Bool.not_eq_true'] at has
  by_cases space : lines[first+i].front.isWhitespace
  · exact space
  have zero : (state lines first asm (first+i)).depth = 0 := by
    rw [state_trivia (Nat.le_refl first) (by omega) ?_,state_first]
    · cases asm <;> rfl
    intro j lo hi
    obtain ⟨h,miss⟩ := u.before (j-first) (by omega) (by omega)
    have live : j < lines.size := by omega
    exact ⟨live,by simpa [Array.getElem_extract,show first+(j-first)=j by omega] using miss⟩
  exact (inside ⟨zero,by simp [margin,space,has.1],by simp [has.2]⟩).elim

theorem visible_length (row : String) : (visible indent row).length = row.length := by
  unfold visible
  split
  · rfl
  · dsimp only
    split
    · rw [blanks_eq]; exact List.length_map _
    · rfl

theorem keep (has : content row) : visible indent row = row := by
  simp [content] at has
  simp [visible,has.2]

theorem member (h : Body lines first b asm) (at_ : i < b.rows.size) :
    ∃ live : first+i < lines.size, b.rows[i] = visible b.indent lines[first+i] ∧
      b.rows[i].length = lines[first+i].length ∧ ((state (lines.extract first b.stop) 0 asm i).depth = 0 → content lines[first+i] → b.indent ≤ padding lines[first+i]) := by
  have range := h.bounds
  have count := h.size
  have sub : i < (lines.extract first b.stop).size := by simp; omega
  have live : first+i < lines.size := by omega
  have pos : b.rows[i] = visible b.indent lines[first+i] := by simp [h.2.2.2.1]
  refine ⟨live,pos,by rw [pos,visible_length],?_⟩
  have aligned := h.2.2.1.2 _ sub
  simpa using aligned

theorem authored (source : Input text lines) (h : Body lines first b asm) (at_ : i < b.rows.size) :
    ∃ row, (text.splitOn "\n")[first+i]? = some row ∧ b.rows[i].length = row.length := by
  obtain ⟨live,_,eq,_⟩ := h.member at_
  have widths := congrArg (fun xs : List Nat => xs[first+i]?) source.widths
  simp only [List.getElem?_map] at widths
  have pos : lines.toList[first+i]? = some lines[first+i] := by simp [live]
  rw [pos] at widths
  cases got : (text.splitOn "\n")[first+i]? with
  | none => simp [got] at widths
  | some row =>
    simp [got] at widths
    exact ⟨row,rfl,eq.trans widths⟩

end Body

end ViveProofs.Parser.Family
