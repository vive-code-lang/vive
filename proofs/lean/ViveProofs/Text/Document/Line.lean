-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Document.Index

/-! Line origins are strictly increasing. A line and column designate
    a character when their index is before the next line and the end
    of the document. Two positions designating the same character
    agree on both coordinates. -/

namespace ViveProofs.Text.Document

open Vive.Surface
open Authoring (Document)

def Position (starts : List Nat) (size : Nat) (site : Site) (offset : Nat) :=
  0 < site.line ∧ 0 < site.column ∧
    ∃ start, starts[site.line-1]? = some start ∧ offset = start + site.column - 1 ∧
      offset < starts[site.line]?.getD size

def Coordinate (doc : Document) := Position doc.starts.toList doc.characterLength

theorem coordinate_iff (doc : Document) (site : Site) (offset : Nat) :
    doc.characterOffset? site = some offset ↔ Coordinate doc site offset := by
  unfold Authoring.Document.characterOffset? Coordinate Position
  simp only [Array.getElem?_toList]
  by_cases line : site.line = 0
  · simp [line, failure, Alternative.failure]
  by_cases col : site.column = 0
  · simp [col, failure, Alternative.failure]
  have l := Nat.pos_of_ne_zero line
  have p := Nat.pos_of_ne_zero col
  simp only [beq_iff_eq,Bool.or_eq_true,line,col,false_or,↓reduceIte,l,p,true_and]
  cases doc.starts[site.line-1]? <;> simp [failure, Alternative.failure]
  omega

theorem breaks_bound (n : Nat) (xs : List Char) (h : p ∈ breaks n xs) : n < p ∧ p ≤ n + xs.length := by
  induction xs generalizing n with
  | nil => cases h
  | cons c xs ih =>
    rw [breaks] at h
    rw [List.length_cons]
    split at h
    · rcases List.mem_cons.mp h with rfl | mem
      · omega
      · have := ih (n+1) mem; omega
    · have := ih (n+1) h; omega

theorem ordered (n : Nat) (xs : List Char) : (breaks n xs).Pairwise (· < ·) := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons c xs ih =>
    rw [breaks]
    split
    · exact .cons (fun _ h => (breaks_bound _ _ h).1) (ih _)
    · exact ih _

theorem origins (text : String) : (lines text).Pairwise (· < ·) :=
  .cons (fun _ h => (breaks_bound _ _ h).1) (ordered _ _)

theorem Position.bound (h : Position (lines text) text.length site offset) : offset < text.length := by
  obtain ⟨_,_,_,_,_,bound⟩ := h
  cases next : (lines text)[site.line]? with
  | none => simpa [next] using bound
  | some n =>
    simp only [next,Option.getD_some] at bound
    rcases List.mem_cons.mp (List.mem_of_getElem? next) with rfl | mem
    · omega
    · have b := (breaks_bound 0 text.toList mem).2
      change n ≤ 0 + text.length at b
      omega

private theorem Position.not_earlier {starts : List Nat} (asc : starts.Pairwise (· < ·))
    (h : Position starts size s i) (k : Position starts size t i) : ¬s.line < t.line := by
  obtain ⟨line,_,_,_,_,limit⟩ := h
  obtain ⟨_,col,start,hit,eq,_⟩ := k
  intro lt
  obtain ⟨inside,e⟩ := List.getElem?_eq_some_iff.mp hit
  have ok : s.line < starts.length := by omega
  have le : starts[s.line] ≤ start := by
    by_cases same : s.line = t.line-1
    · simpa only [same,e] using (Nat.le_refl start)
    · have less : s.line < t.line - 1 := by omega
      have := List.pairwise_iff_getElem.mp asc _ _ ok inside less
      omega
  rw [List.getElem?_eq_getElem ok] at limit
  change i < starts[s.line] at limit
  omega

theorem Position.unique {starts : List Nat} (asc : starts.Pairwise (· < ·))
    (h : Position starts size s i) (k : Position starts size t i) : s.line = t.line ∧ s.column = t.column := by
  have l := Position.not_earlier asc h k
  have r := Position.not_earlier asc k h
  have eq : s.line = t.line := by omega
  obtain ⟨_,a,j,one,hj,_⟩ := h
  obtain ⟨_,b,m,two,hm,_⟩ := k
  rw [eq,two] at one
  cases one
  exact ⟨eq,by omega⟩

theorem Indexed.position_iff (h : Indexed text doc) (site : Site) (offset : Nat) :
    doc.characterOffset? site = some offset ↔ Position (lines text) text.length site offset := by
  rw [coordinate_iff,Coordinate,h.starts,h.length]

end ViveProofs.Text.Document
