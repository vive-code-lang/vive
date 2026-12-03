-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Inspection

/-! A complete trivia line spans zero or more hidden line feeds.
    All its maximal lexical pieces are invisible. It stops at an
    exposed line feed or the end of source. -/
namespace ViveProofs.CoreSyntax.Comments
open Grammar.Lexer (Category select Longest)
open Text (Suffix width)
open Vive.Surface.Lexer (LineInfo inspectLine)

inductive Trivia : List Char → Nat → Prop
  | eof : Trivia [] 0
  | lf : Trivia ('\n'::cs) 0
  | more (other : c ≠ '\n') (quiet : (select true c cs).visible = false)
      (best : Longest ((select true c cs).form true c) (c::cs) piece rest)
      (moves : piece ≠ []) (next_ : Trivia rest n) :
      Trivia (c::cs) (piece.count '\n'+n)

private theorem visible (kind : Category) (piece : List Char) : (kind.emitted piece).isSome = kind.visible := by
  cases kind <;> rfl

private theorem unseen : (included info pos kind piece).visible = false ↔ info.visible = false ∧ kind.visible = false := by
  simp [included,visible]

private theorem Inspection.quiet (h : Inspection xs pos info result) (eq : result = some final)
    (silent_ : final.visible = false) : info.visible = false ∧ ∃ n, Trivia xs n ∧ final.count = info.count+n := by
  induction h with
  | eof => cases eq; exact ⟨silent_,_,.eof,rfl⟩
  | lf => cases eq; exact ⟨silent_,_,.lf,rfl⟩
  | fail => cases eq
  | more ne best move _ ih =>
    obtain ⟨blank,n,t,rows⟩ := ih eq
    obtain ⟨initial,quiet⟩ := unseen.mp blank
    exact ⟨initial,_,.more ne quiet best move t,by simpa [included,Nat.add_assoc] using rows⟩

private theorem Trivia.inspect {info : LineInfo} (h : Trivia xs n) (blank : info.visible = false) :
    ∃ out, Inspection xs pos info (some out) ∧ out.visible = false ∧ out.count = info.count+n := by
  induction h generalizing info pos with
  | eof => exact ⟨_,.eof,blank,rfl⟩
  | lf => exact ⟨_,.lf,blank,rfl⟩
  | @more c cs piece rest n ne quiet best move tail ih =>
    obtain ⟨out,read,no,eq⟩ := ih (pos:=pos+width piece) (info:=included info pos (select true c cs) piece)
      (unseen.mpr ⟨blank,quiet⟩)
    exact ⟨out,.more ne best move read,no,by simpa [included,Nat.add_assoc] using eq⟩

theorem trivia_iff (src : Suffix text pos xs) :
    (∃ info, (inspectLine text pos 1 {}).toOption = some info ∧ info.visible = false ∧ info.count = n) ↔ Trivia xs n := by
  constructor
  · rintro ⟨info,read,quiet,rfl⟩
    obtain ⟨_,_,h,eq⟩ := ((inspectLine_iff src).mp read).quiet rfl quiet
    rw [eq]
    simpa using h
  · intro h
    obtain ⟨info,read,quiet,eq⟩ := h.inspect (pos:=pos) (info:={}) rfl
    exact ⟨info,(inspectLine_iff src).mpr read,quiet,by simpa using eq⟩

end ViveProofs.CoreSyntax.Comments
