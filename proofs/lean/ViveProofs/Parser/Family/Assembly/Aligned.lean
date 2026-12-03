-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Prefix
import ViveProofs.Parser.Family.Body.Rows

/-! A pipe-marked assembly row is a content row. The source reader
    has established that its indentation contains the entire prefix
    removed from the template. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyBody (content note visible)
open Vive.Source.Comments (blank blanks)
open CoreSyntax.Comments (blanks_eq)
open Text (Suffix window width)

namespace Assembly

def Pipe (row : String) := ∃ tail, row.toList.dropWhile Char.isWhitespace = '|' :: tail

def Aligned (row : String) (indent : Nat) := Pipe row → indent ≤ (spaces row).length

theorem Payload.pipe (h : Payload row raw) : Pipe row := ⟨_,h⟩

private theorem kept (xs : List Char) : Text.dropEnd Char.isWhitespace ('|' :: xs) ≠ [] := by
  intro empty
  have eq := Text.dropEnd_append Char.isWhitespace ('|' :: xs)
  rw [empty,List.nil_append] at eq
  have mem : '|' ∈ (('|'::xs).reverse.takeWhile Char.isWhitespace).reverse := by rw [eq]; simp
  have hit := List.all_eq_true.mp List.all_takeWhile _ (List.mem_reverse.mp mem)
  exact (by decide : ¬'|'.isWhitespace) hit

private theorem notNote (h : Pipe row) : ¬note row := by
  obtain ⟨tail,start⟩ := h
  have all : Suffix row 0 (row.toList ++ []) := by simpa using Suffix.start row
  have field := all.afterWhile Char.isWhitespace
  rw [start,Nat.zero_add] at field
  let win := window row (width (spaces row)) ('|'::tail)
  have front : win.front = '|' := field.front_window
  have no : (win.dropPrefix? "//".toSubstring).isSome = false := by
    cases q : win.dropPrefix? "//".toSubstring with
    | none => rfl
    | some more =>
      obtain ⟨_,wrong,_⟩ := (field.dropPrefix_window "//").mp q
      cases wrong
  unfold note
  rw [trim,start]
  change ¬(win.front == '#' || (win.dropPrefix? "//".toSubstring).isSome)
  simp [front,no]

theorem Pipe.content (h : Pipe row) : content row := by
  have clear := notNote h
  obtain ⟨tail,raw⟩ := h
  have nonempty : row.trim.isEmpty = false := by
    rw [Text.filled,Text.trim]
    change Text.dropEnd _ (row.toList.dropWhile Char.isWhitespace) ≠ []
    rw [raw]
    exact kept tail
  simp [Vive.Surface.Frame.FamilyBody.content,nonempty,clear]

private theorem protected_ (row : String) : ¬Pipe (blanks row) := by
  rintro ⟨tail,raw⟩
  have pick : '|' ∈ (blanks row).toList := by
    rw [←List.takeWhile_append_dropWhile (l:=(blanks row).toList) (p:=Char.isWhitespace),raw]; simp
  rw [blanks_eq] at pick
  obtain ⟨c,_,eq⟩ := List.mem_map.mp pick
  unfold blank at eq
  split at eq <;> simp_all

private theorem original (h : Pipe (visible indent row)) : visible indent row = row := by
  have either : visible indent row = row ∨ visible indent row = blanks row := by
    unfold visible; dsimp only; split <;> first | exact .inl rfl | split <;> simp
  rcases either with ok | hide
  · exact ok
  · rw [hide] at h; exact (protected_ row h).elim

theorem aligned (h : Body lines first part) (at_ : i < part.rows.size) : Aligned part.rows[i] part.indent := by
  obtain ⟨live,pos,_,fits⟩ := h.member at_
  intro pipe
  rw [pos] at pipe
  have same := original pipe
  rw [same] at pipe
  rw [pos,same]
  have b := fits pipe.content
  rwa [Body.padding_eq] at b

end Assembly

end ViveProofs.Parser.Family
