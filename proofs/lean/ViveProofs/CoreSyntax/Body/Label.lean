-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Body
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.CoreSyntax.Unicode.Lines

/-! C-LEX-001. A terminal colon on the first token marks a label.
    The body reader validates its spelling as a physical identifier.
    Later tokens on that line belong to the labeled instruction. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Source (statement)
open Vive.Core (Line)
open ViveProofs.Text

def Mark (token name : String) := token.toList = name.toList ++ [':']

inductive Statement : List String → Option String → List String → Prop where
  | empty : Statement [] none []
  | unmarked (plain : ∀ name, ¬Mark w name) : Statement (w :: ws) none (w :: ws)
  | marked (found : Mark w name) : Statement (w :: ws) (some name) ws

private theorem colon (w : String) : w.endsWith ":" ↔ ∃ name, Mark w name := by
  rw [endsWith_iff]
  exact ⟨fun ⟨xs,h⟩ => ⟨String.mk xs,h⟩, fun ⟨name,h⟩ => ⟨name.toList,h⟩⟩

theorem statement_plain {w : String} (no : ':' ∉ w.toList) : statement (w :: ws) = (none, w :: ws) := by
  have plain : ¬ w.endsWith ":" := by
    intro hit
    obtain ⟨_,src⟩ := (endsWith_iff w ":").mp hit
    rw [src] at no
    exact no (List.mem_append.mpr (.inr (.head _)))
  rw [statement,if_neg plain]

theorem statement_iff : statement words = (label,body) ↔ Statement words label body := by
  constructor
  · intro read
    cases words with
    | nil => cases read; exact .empty
    | cons w ws =>
      rw [statement] at read
      split at read <;> cases read
      · rename_i suffix
        exact .marked ((endsWith_dropRight w ":").mp suffix)
      · rename_i no
        exact .unmarked fun name mark => no ((colon w).mpr ⟨name,mark⟩)
  · intro s
    cases s with
    | empty => rfl
    | @unmarked w _ plain =>
      have no : ¬ w.endsWith ":" := fun hit => by
        obtain ⟨name,h⟩ := (colon w).mp hit
        exact plain name h
      rw [statement, if_neg no]
    | @marked w name _ h =>
      have trimmed : w.dropRight 1 = name := dropRight_of_append h
      rw [statement, if_pos ((colon w).mpr ⟨name,h⟩), trimmed]

theorem parts (h : statement ws = (label,args)) : (label.map (· ++ ":")).toList ++ args = ws := by
  cases statement_iff.mp h with
  | empty | unmarked => rfl
  | @marked w n tail mark =>
    have eq : n ++ ":" = w := String.ext mark.symm
    simp [eq]

def writtenLabel (line : Line) := (statement line.words).1

theorem writtenLabel_iff : writtenLabel line = some name ↔
    ∃ w ws, line.words = w :: ws ∧ Mark w name := by
  constructor
  · intro hit
    have pair : statement line.words = (some name, (statement line.words).2) := by
      rw [← hit]; rfl
    have st := statement_iff.mp pair
    generalize (statement line.words).2 = rest at st
    generalize line.words = words at st
    cases st with
    | marked ok => exact ⟨_,_,rfl,ok⟩
  · rintro ⟨w,ws,e,m⟩
    rw [writtenLabel,e,statement_iff.mpr (.marked m)]

theorem statement_source_iff (cursor : Suffix s i source) :
    statement (Vive.Source.lineTokens ⟨s,⟨i⟩,⟨Vive.Source.lineEnd s i⟩⟩) = (label,body) ↔
      ∃ part rest words, Unicode.FirstLine source part rest ∧ Unicode.Sentence part words ∧
        Statement words label body := by
  rw [statement_iff]
  constructor
  · intro parsed
    obtain ⟨part,rest,first,lex⟩ := (Unicode.lineWords_iff cursor).mp rfl
    exact ⟨part,rest,_,first,lex,parsed⟩
  · rintro ⟨part,rest,words,first,lex,parsed⟩
    rwa [(Unicode.lineWords_iff cursor).mpr ⟨part,rest,first,lex⟩]

end ViveProofs.CoreSyntax.Body
