-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Buckets
import ViveProofs.Diagnostics.Editor.Position.Order
import ViveProofs.Diagnostics.Editor.Position.Coordinates

/-! A reported token column selects its unique authored spelling from the actual row bucket. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token lexFrame)

theorem token_iff (read : lexFrame path text 1 = .ok ts) (positive : 0 < n) :
    t ∈ (Document.parse path text).row n ↔ t ∈ ts ∧ t.text ≠ "<eof>" ∧ t.line = n := by
  constructor
  · intro mem
    obtain ⟨hit,real,eq⟩ := found read mem
    obtain ⟨s⟩ := emitted read hit real
    have line := s.line
    exact ⟨hit,real,by omega⟩
  · rintro ⟨hit,real,rfl⟩
    obtain ⟨s⟩ := emitted read hit real
    rw [←Array.mem_toList,lexed read s.stored]
    simp [pick,hit,real]

def reportAt (position : Nat) (x : Token) := decide (x.column + x.text.length > position)

def covers (t : Token) (col : Nat) := t.column ≤ col ∧ col < t.column+t.text.length

private theorem exact_ {t : Token} {xs : List Token} (at_ : covers t col)
    (all : ∀ x ∈ xs, x.line = t.line) (ordered_ : xs.Pairwise Before) (member : t ∈ xs) :
    xs.find? (reportAt col) = some t := by
  induction xs with
  | nil => contradiction
  | cons head xs ih =>
    rw [List.find?_cons]
    rcases List.mem_cons.mp member with rfl | later
    · simp [reportAt,at_.2]
    have before := (List.pairwise_cons.mp ordered_).1 _ later
    have eq := all head List.mem_cons_self
    have no : reportAt col head = false := by
      have lower := at_.1
      unfold Before Ahead at before
      simp only [reportAt,decide_eq_false_iff_not]
      omega
    simp only [no,Bool.false_eq_true,↓reduceIte]
    exact ih (fun t m => all t (List.mem_cons_of_mem _ m)) (List.pairwise_cons.mp ordered_).2 later

private theorem list (xs : Array Token) (predicate : Token → Bool) :
    xs.find? predicate = xs.toList.find? predicate := by cases xs; simp

theorem selected_token {t : Token} {xs : Array Token} (covers_ : covers t col)
    (all : ∀ x ∈ xs, x.line = t.line) (sorted : xs.toList.Pairwise Before) (member : t ∈ xs) :
    xs.find? (reportAt col) = some t := by
  rw [list]
  exact exact_ covers_ (by simpa using all) sorted (Array.mem_toList.mpr member)

/-- A diagnostic naming a scalar of a lexer token selects precisely
    that token. Source order excludes all earlier same-line tokens. -/
theorem covering (read : lexFrame path text 1 = .ok ts) (hit : t ∈ ts) (real : t.text ≠ "<eof>") (at_ : covers t col) :
    ((Document.parse path text).row t.line).find? (reportAt col) = some t := by
  obtain ⟨s⟩ := emitted read hit real
  have pos : 0 < t.line := by rw [s.line];omega
  have same := token_iff (t := t) read pos
  rw [list]
  refine exact_ at_ ?_ ?_ (Array.mem_toList.mpr (same.mpr ⟨hit,real,rfl⟩))
  · intro t mem
    exact ((token_iff read pos).mp (Array.mem_toList.mp mem)).2.2
  · rw [lexed read s.stored]
    exact (lexFrame_order read).tokens.filter _

theorem Spelling.covers {t : Token} (src : Spelling text t) : Position.covers t t.column := by
  have := src.nonempty
  constructor <;> omega

theorem picks (read : lexFrame path text 1 = .ok ts) (hit : t ∈ ts) (real : t.text ≠ "<eof>") :
    ((Document.parse path text).row t.line).find? (reportAt t.column) = some t := by
  obtain ⟨s⟩ := emitted read hit real
  exact covering read hit real s.covers

end Position

end ViveProofs.Diagnostics.Editor
