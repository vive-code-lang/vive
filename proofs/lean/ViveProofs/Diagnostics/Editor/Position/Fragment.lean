-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Spelling
import ViveProofs.Text.Split

/-! Transfer a token recognized in isolation to its original line and spelling in the whole document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Site Token)
open Grammar.Lexer (SingleLine Located)
open Text (Delimited)

def Following (cs : List Char) := cs = [] ∨ ∃ rest, cs = '\n' :: rest

private theorem before_line (h : SingleLine ys) (copy : xs ++ '\n' :: tail = ys ++ more) : ∃ suffix, xs = ys ++ suffix := by
  induction ys generalizing xs with
  | nil => exact ⟨_,rfl⟩
  | cons d ys ih =>
    obtain ⟨no,ok⟩ := List.forall_mem_cons.mp h
    cases xs with
    | nil => exact (no (List.cons.inj copy).1.symm).elim
    | cons c xs =>
      obtain ⟨rfl,eq⟩ := List.cons.inj copy
      obtain ⟨suffix,copy⟩ := ih ok eq
      exact ⟨suffix,congrArg (List.cons c) copy⟩

theorem CompleteToken.extend (h : CompleteToken mode word rest) (extra : Following tail) : CompleteToken mode word (rest ++ tail) := by
  rcases extra with rfl | ⟨_,rfl⟩
  · simpa using h
  refine ⟨rfl,h.valid,?_⟩
  intro candidate suffix eq form
  rw [←List.append_assoc] at eq
  obtain ⟨more,old⟩ := before_line form.line eq
  exact h.longest candidate more old form

/-- One physical LF-delimited fragment, including the possible
    empty final fragment, at its zero-based line in the input. -/
structure Piece (chars : List Char) (line : Nat) (fragment : String) where
  previous : List Char
  tail : List Char
  start : Boundary previous
  number : previous.count '\n' = line
  whole : chars = previous ++ fragment.toList ++ tail
  clean : '\n' ∉ fragment.toList
  following : Following tail

private theorem Boundary.add {xs : List Char} (h : Boundary ys) : Boundary (xs ++ '\n' :: ys) := by
  rcases h with rfl|⟨rest,rfl⟩
  · exact .inr ⟨xs,rfl⟩
  · exact .inr ⟨xs ++ '\n' :: rest,by simp⟩

private def Piece.first (h : '\n' ∉ xs) (extra : Following rest) : Piece (xs ++ rest) 0 (String.mk xs) :=
  ⟨[],rest,.inl rfl,rfl,rfl,h,extra⟩

private def Piece.add (h : Piece chars n segment) (xs : List Char) (plain : '\n' ∉ xs) :
    Piece (xs ++ '\n' :: chars) (n+1) segment := by
  refine ⟨xs ++ '\n' :: h.previous,h.tail,h.start.add,?_,?_,h.clean,h.following⟩
  · simp [List.count_eq_zero_of_not_mem plain,h.number]
  · exact (congrArg (fun cs => xs ++ '\n' :: cs) h.whole).trans (by simp [List.append_assoc])

private theorem part {i : Nat} (stream : Delimited '\n' cs rows) (hit : rows[i]? = some text) :
    Nonempty (Piece cs i text) := by
  induction stream generalizing i with
  | last plain =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      simpa using Nonempty.intro (Piece.first plain (.inl rfl))
    | succ _ => simp at hit
  | more clean _ ih =>
    cases i with
    | zero => cases Option.some.inj hit; exact ⟨Piece.first clean (.inr ⟨_,rfl⟩)⟩
    | succ _ =>
      obtain ⟨piece⟩ := ih hit
      exact ⟨piece.add _ clean⟩

theorem split_line {i : Nat} {text : String} (hit : (text.splitOn "\n")[i]? = some fragment) :
    Nonempty (Piece text.toList i fragment) := part ((Text.splitOn_iff text '\n').mp rfl) hit

theorem Piece.scanned {text : String} (seg : Piece text.toList i frag)
    (found : Located true (.atPosition (i+1) 1) frag.toList t) : Nonempty (Scanned text t) ∧ t.line = i+1 := by
  obtain ⟨pre,tail,eq,place,best⟩ := location found
  have clean : SingleLine pre := by
    intro x mem e
    subst x
    exact seg.clean (by rw [eq]; exact List.mem_append_left _ mem)
  rw [Grammar.Lexer.advance_same _ _ clean,Nat.add_comm 1] at place
  have unchanged : t.line = i+1 := congrArg (·.line) place
  refine ⟨⟨.make seg.previous pre (tail ++ seg.tail) ?_ seg.start clean ?_ (best.extend seg.following)⟩,unchanged⟩
  · have whole := seg.whole
    rw [eq] at whole
    simpa [List.append_assoc] using whole
  · rw [seg.number]; exact place

theorem Piece.spelling {text : String} (seg : Piece text.toList i frag)
    (found : Located true (.atPosition (i+1) 1) frag.toList t) : Nonempty (Spelling text t) ∧ t.line = i+1 :=
  let ⟨v,n⟩ := seg.scanned found
  ⟨Scanned.exists_spelling v,n⟩

end Position

end ViveProofs.Diagnostics.Editor
