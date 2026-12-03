-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Document.Line
import ViveProofs.Text.Document.Slice
import ViveProofs.Grammar.Lexer.Position

/-! The document's checked lookup is the inverse of advancing the
    lexer cursor through a prefix of Unicode scalars. A position
    identifies one character, including the newline itself. -/

namespace ViveProofs.Text.Document

open Vive.Surface
open Authoring (Document)

open Grammar.Lexer (advance tick)

private def Tracks (last : Site) (lines : List Nat) (line i : Nat) :=
  line ≤ last.line ∧ 0 < last.column ∧
    ∃ start, lines[last.line-line]? = some start ∧ start + last.column = i+1 ∧
      ∀ next, lines[last.line-line+1]? = some next → i < next

private theorem carry {lines : List Nat} {line i : Nat} (h : Tracks s lines (line+1) i) (x : Nat) :
    Tracks s (x::lines) line i := by
  have lt := h.1
  unfold Tracks at *
  have eq : s.line-line = (s.line-(line+1))+1 := by omega
  simp only [eq,List.getElem?_cons_succ]
  exact ⟨by omega,h.2⟩

private theorem progress (pre rest : List Char) (line column start ordinal : Nat)
    (bound : start+column = ordinal+1) (positive : 0 < column) :
    Tracks (advance (.atPosition line column) pre)
      (start :: breaks ordinal (pre++rest)) line (ordinal+pre.length) := by
  induction pre generalizing line column start ordinal with
  | nil =>
    have next (n) (mem : (breaks ordinal rest)[0]? = some n) :=
      (breaks_bound ordinal rest (List.mem_of_getElem? mem)).1
    unfold Tracks
    simp only [Grammar.Lexer.advance_nil,Site.atPosition,List.nil_append,List.length_nil,Nat.add_zero,Nat.sub_self,
      List.getElem?_cons_zero,List.getElem?_cons_succ]
    exact ⟨by omega,positive,start,rfl,bound,next⟩
  | cons c pre ih =>
    rw [List.cons_append,Grammar.Lexer.advance_cons,breaks]
    have size : ordinal+(c::pre).length = (ordinal+1)+pre.length := by rw [List.length_cons]; omega
    rw [size]
    by_cases lf : c = '\n'
    · rw [if_pos lf,tick,if_pos lf]
      exact carry (ih (line+1) 1 (ordinal+1) (ordinal+1) rfl (by omega)) start
    · rw [if_neg lf,tick,if_neg lf]
      exact ih line (column+1) start (ordinal+1) (by omega) (by omega)

def here (pre : List Char) := advance (.atPosition 1 1) pre

theorem position_of_parts {text : String} (parts : text.toList = before ++ rest) (live : rest ≠ []) :
    Position (lines text) text.length (here before) before.length := by
  have eq : text.length = before.length + rest.length := by
    change text.toList.length = _
    rw [parts,List.length_append]
  have prog := progress before rest 1 1 0 0 rfl (by decide)
  rw [← parts,Nat.zero_add] at prog
  change Tracks (here before) (lines text) 1 before.length at prog
  obtain ⟨line,col,start,hit,bound,next⟩ := prog
  refine ⟨line,col,start,hit,by omega,?_⟩
  cases look : (lines text)[(here before).line]? with
  | none =>
    have size : 0 < rest.length := by cases rest <;> simp_all
    change before.length < text.length
    omega
  | some n =>
    apply next n
    rwa [Nat.sub_add_cancel line]

def point (text : String) (i : Nat) := here (text.toList.take i)

theorem position_at {text : String} (bound : i < text.length) :
    Position (lines text) text.length (point text i) i := by
  have inside : i < text.toList.length := bound
  have live : text.toList.drop i ≠ [] := by
    intro e
    have h := congrArg List.length e
    simp only [List.length_drop,List.length_nil] at h
    omega
  simpa only [List.length_take,Nat.min_eq_left (Nat.le_of_lt inside),point] using
    position_of_parts (List.take_append_drop i text.toList).symm live

def At (text : String) (site : Site) (offset : Nat) :=
  offset < text.length ∧ site.line = (point text offset).line ∧ site.column = (point text offset).column

theorem at_iff (text : String) (site : Site) (i : Nat) :
    Position (lines text) text.length site i ↔ At text site i := by
  constructor
  · intro h
    exact ⟨h.bound,Position.unique (origins text) h (position_at h.bound)⟩
  · rintro ⟨inside,line,col⟩
    unfold Position
    rw [line,col]
    exact position_at inside

theorem Indexed.offset_iff (h : Indexed text doc) (site : Site) (i : Nat) :
    doc.characterOffset? site = some i ↔ At text site i := (h.position_iff site i).trans (at_iff text site i)

theorem At.unique (h : At text site i) (k : At text site j) : i = j :=
  Option.some.inj (((indexed text).offset_iff ..).mpr h |>.symm.trans (((indexed text).offset_iff ..).mpr k))

theorem Indexed.atSite (h : Indexed text doc) (siteAt : At text site i) :
    doc.atSite site = ⟨width (text.toList.take i)⟩ := by
  obtain ⟨_,_,start,hit,eq,_⟩ := (coordinate_iff ..).mp ((h.offset_iff ..).mpr siteAt)
  rw [Array.getElem?_toList] at hit
  obtain ⟨inside,found⟩ := Array.getElem?_eq_some_iff.mp hit
  rw [Authoring.Document.atSite,getElem!_pos doc.starts _ inside,found,← eq,h.byteOffset (Nat.le_of_lt siteAt.1)]

end ViveProofs.Text.Document
