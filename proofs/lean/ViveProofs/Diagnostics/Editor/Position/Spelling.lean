-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Lines
import ViveProofs.Grammar.Lexer.Locations

/-! Recover the exact original spelling and preceding line segment for each emitted token. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token Site lex)
open Grammar.Lexer (SingleLine Located advance tick)

theorem parts (pre : List Char) : ∃ rows tail, Boundary rows ∧ SingleLine tail ∧ pre = rows ++ tail := by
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

open Grammar.Lexer (Longest Lexeme)

def CompleteToken (word rest : List Char) := Longest Lexeme (word ++ rest) word rest

theorem location (h : Located site src t) :
    ∃ before rest, src = before ++ (t.text.toList ++ rest) ∧
      t = (Grammar.Lexer.advance site before).token t.text ∧ CompleteToken t.text.toList rest := by
  obtain ⟨p,_,_,r,seen,_,best,eq⟩ := h
  refine ⟨p,r,by rw [seen.split,best.split],eq,?_⟩
  unfold CompleteToken
  rw [←best.split]
  exact best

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
  extent : t.width = t.text.length
  single : t.continuation? = none

/-- A maximal lexer token distinguished from a composite spelling. -/
structure Scanned (text : String) (t : Token) extends Spelling text t where
  at_ : t = (Site.atPosition (rows.count '\n'+1) (before.length+1)).token t.text
  maximal : CompleteToken t.text.toList rest

def Scanned.make {t : Token} {text : String} (rows before rest : List Char)
    (eq : text.toList = rows ++ before ++ t.text.toList ++ rest)
    (boundary : Boundary rows) (clean : SingleLine before)
    (loc : t = (Site.atPosition (rows.count '\n'+1) (before.length+1)).token t.text)
    (best : CompleteToken t.text.toList rest) : Scanned text t := by
  have nonempty : 0 < t.text.toList.length := by
    cases e : t.text.toList with
    | nil => exact (Lexeme.not_nil (e ▸ best.valid)).elim
    | cons => simp
  exact ⟨⟨rows,before,rest,eq,boundary,clean,best.valid.line,nonempty,congrArg (·.line) loc,congrArg (·.column) loc,
    congrArg Token.width loc,congrArg Token.continuation? loc⟩,loc,best⟩

theorem Scanned.identity (w : Scanned text t) :
    t = (Grammar.Lexer.advance (.atPosition 1 1) (w.rows ++ w.before)).token t.text := by
  rw [origin w.boundary w.prefix_]
  exact w.at_

theorem scanned (h : Located (.atPosition 1 1) text.toList t) : Nonempty (Scanned text t) := by
  obtain ⟨pre,rest,split_,loc,best⟩ := location h
  obtain ⟨rows,before,start,old,rfl⟩ := parts pre
  rw [origin start old] at loc
  exact ⟨.make rows before rest (by simpa [List.append_assoc] using split_) start old loc best⟩

theorem emitted_token (read : lex path text 1 = .ok ts) (mem : t ∈ ts) (actual : t.text ≠ "<eof>") :
    Nonempty (Scanned text t) := by
  obtain ⟨body,eq,all⟩ := Grammar.Lexer.lex_located read
  have found := Array.mem_toList.mpr mem
  rw [eq] at found
  rcases List.mem_append.mp found with old|last
  · exact scanned (all t old)
  · exact (actual (by rw [List.mem_singleton.mp last];rfl)).elim

theorem Scanned.exists_spelling (h : Nonempty (Scanned text t)) : Nonempty (Spelling text t) :=
  let ⟨v⟩ := h
  ⟨v.toSpelling⟩

theorem spelling (h : Located (.atPosition 1 1) text.toList t) : Nonempty (Spelling text t) :=
  Scanned.exists_spelling (scanned h)

theorem emitted (read : lex path text 1 = .ok ts) (mem : t ∈ ts) (actual : t.text ≠ "<eof>") :
    Nonempty (Spelling text t) :=
  Scanned.exists_spelling (emitted_token read mem actual)

end Position

end ViveProofs.Diagnostics.Editor
