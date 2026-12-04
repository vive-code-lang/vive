-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Trivia
import ViveProofs.CoreSyntax.File.Location
import ViveProofs.Text.StripPrefix

/-! A standalone slash note starts with a comment opener after
    the row's leading spaces. The whole lexical line, including
    any trailing text on a closing row, must consist of trivia. -/
namespace ViveProofs.CoreSyntax.Comments
open Text (Suffix window width)
open Vive.Source.Rows (Row)
open Vive.Surface.Lexer (startsNote noteRows? inspectLine)

def Slash (row : List Char) :=
  let head := row.dropWhile Char.isWhitespace
  (∃ more, head = "//".toList ++ more) ∨ ∃ more, head = "/*".toList ++ more

theorem slash_iff (src : Suffix text pos (raw++rest)) : startsNote (window text pos raw) ↔ Slash raw := by
  have before : Suffix text pos (raw.takeWhile Char.isWhitespace ++ (raw.dropWhile Char.isWhitespace ++ rest)) := by
    rwa [←List.append_assoc,List.takeWhile_append_dropWhile]
  simp only [startsNote,src.trimLeft_window,Bool.or_eq_true,Option.isSome_iff_exists,before.advance.dropPrefix_window]
  constructor
  · rintro (⟨_,tail,eq,_⟩|⟨_,tail,eq,_⟩)
    · exact .inl ⟨tail,eq⟩
    · exact .inr ⟨tail,eq⟩
  · rintro (⟨tail,eq⟩|⟨tail,eq⟩)
    · exact .inl ⟨_,tail,eq,rfl⟩
    · exact .inr ⟨_,tail,eq,rfl⟩

def Note (text : String) (r : Row) (n : Nat) :=
  let row := r.slice.toString.toList
  Slash row ∧ ∃ more, Suffix text r.slice.startPos.byteIdx (row++more) ∧ Trivia (row++more) n

private theorem option_iff : noteRows? r = some n ↔ startsNote r ∧
    ∃ info, (inspectLine r.str r.startPos.byteIdx 1 {}).toOption = some info ∧ info.visible = false ∧ info.count = n := by
  unfold noteRows?
  cases startsNote r
  · simp [guard]; intro err; cases err
  · cases (inspectLine r.str r.startPos.byteIdx 1 {}).toOption with
    | none => simp [guard]
    | some x => cases e : x.visible <;> simp [guard,e]; intro err; cases err

theorem note_iff (h : File.Authored text r) : noteRows? r.slice = some n ↔ Note text r n := by
  obtain ⟨more,src⟩ := h.spelling
  have slash := slash_iff src
  rw [h.window] at slash
  rw [option_iff,slash,h.source]
  apply and_congr_right
  intro _
  constructor
  · intro quiet; exact ⟨more,src,(trivia_iff src).mp quiet⟩
  · rintro ⟨_,suffix_,quiet⟩; exact (trivia_iff suffix_).mpr quiet

end ViveProofs.CoreSyntax.Comments
