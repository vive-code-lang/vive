-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Lines
import ViveProofs.Grammar.Lexer.Locations

/-! Recover the exact original spelling and preceding line segment for each emitted token. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token Site lexFrame)
open Grammar.Lexer (SingleLine Located advance tick)

private theorem parts (pre : List Char) : ∃ rows tail, Boundary rows ∧ SingleLine tail ∧ pre = rows ++ tail := by
  induction pre with
  | nil => exact ⟨[],[],.inl rfl,List.forall_mem_nil _,rfl⟩
  | cons c cs ih =>
    obtain ⟨_,tail,rfl|⟨xs,rfl⟩,end_,rfl⟩ := ih
    · by_cases lf : c = '\n'
      · subst c; exact ⟨['\n'],cs,.inr ⟨[],rfl⟩,end_,rfl⟩
      · exact ⟨[],c::cs,.inl rfl,List.forall_mem_cons.mpr ⟨lf,end_⟩,rfl⟩
    · exact ⟨(c::xs) ++ ['\n'],tail,.inr ⟨_,rfl⟩,end_,rfl⟩

private theorem line {rows : List Char} (start : Boundary rows) :
    Grammar.Lexer.advance (.atPosition 1 1) rows = .atPosition (rows.count '\n'+1) 1 := by
  rcases start with rfl | ⟨pre,rfl⟩
  · rfl
  · simp [tick,Grammar.Lexer.advance_line,Site.atPosition,Nat.add_comm]

private theorem origin (begins : Boundary rows) (same : SingleLine tail) :
    Grammar.Lexer.advance (.atPosition 1 1) (rows ++ tail) = .atPosition (rows.count '\n'+1) (tail.length+1) := by
  rw [Grammar.Lexer.advance_append,line begins,Grammar.Lexer.advance_same _ _ same,Nat.add_comm 1]

/-- A document token is the exact substring following the last LF
    and its preceding same-line characters. -/
structure Spelling (text : String) (t : Token) where
  rows : List Char
  before : List Char
  rest : List Char
  exact_ : text.toList = rows ++ before ++ t.text.toList ++ rest
  boundary : Boundary rows
  prefix_ : SingleLine before
  token : SingleLine t.text.toList
  nonempty : 0 < t.text.length
  line : t.line = rows.count '\n'+1
  column : t.column = before.length+1

theorem spelling (h : Located mode (.atPosition 1 1) text.toList t) : Nonempty (Spelling text t) := by
  obtain ⟨pre,rest,split_,loc⟩ := h.source
  obtain ⟨rows,before,start,old,rfl⟩ := parts pre
  have ne : t.text.toList ≠ [] := fun e => Grammar.Lexer.Lexeme.not_nil (e ▸ h.form)
  have nonempty : 0 < t.text.toList.length := by
    cases e : t.text.toList with
    | nil => exact (ne e).elim
    | cons => simp
  rw [origin start old] at loc
  exact ⟨⟨rows,before,rest,by simpa [List.append_assoc] using split_,start,old,
    h.form.line,nonempty,congrArg (·.line) loc,congrArg (·.column) loc⟩⟩

theorem emitted (read : lexFrame path text 1 = .ok ts) (mem : t ∈ ts) (actual : t.text ≠ "<eof>") :
    Nonempty (Spelling text t) := by
  obtain ⟨body,eq,all⟩ := Grammar.Lexer.lexMixed_located read
  have found := Array.mem_toList.mpr mem
  rw [eq] at found
  rcases List.mem_append.mp found with old|last
  · exact spelling (all t old)
  · exact (actual (by rw [List.mem_singleton.mp last];rfl)).elim

end Position

end ViveProofs.Diagnostics.Editor
