-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Fragment
import ViveProofs.Diagnostics.Editor.Position.Fallback
import ViveProofs.Diagnostics.Editor.Position.Picks

/-! Token positions and ordering in a document with any lexer outcome. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token lexFrame)

/-- All real tokens in a single row are ordered, disjoint and
    spelled at their stated coordinates in the original text. -/
structure Row (text : String) (line : Nat) (tokens : Array Token) : Prop where
  sorted : tokens.toList.Pairwise Before
  picked : ∀ t ∈ tokens, Nonempty (Scanned text t) ∧ t.line = line

theorem Row.source (r : Row text line ts) (t) (mem : t ∈ ts) : Nonempty (Spelling text t) ∧ t.line = line :=
  let ⟨v,n⟩ := r.picked t mem
  ⟨Scanned.exists_spelling v,n⟩

private theorem Row.empty : Row text n #[] := ⟨by simp,by simp⟩

private theorem Row.lexed (ok : lexFrame path text 1 = .ok ts) :
    Row text (i+1) ((Document.parse path text).row (i+1)) := by
  constructor
  · by_cases h : (i+1)-1 < (Document.parse path text).map.positions.size
    · rw [Position.lexed ok h]
      exact (lexFrame_order ok).tokens.filter _
    rw [←extent_eq ok] at h
    unfold Document.row
    rw [getElem?_neg (Document.parse path text).rows ((i+1)-1) h]
    simp
  · intro t mem
    obtain ⟨found,real,line⟩ := (token_iff ok (by omega)).mp mem
    exact ⟨emitted_token ok found real,line⟩

private theorem Row.recovered (r : Fragment path text i ts) : Row text (i+1) ts := by
  rcases r with rfl|⟨line,terms,part,ok,rfl⟩
  · exact Row.empty
  obtain ⟨piece⟩ := split_line part
  constructor
  · rw [Array.toList_pop,List.dropLast_eq_take]
    exact (lexFrame_order ok).tokens.sublist (List.take_sublist ..)
  · intro t mem
    have earlier := Array.mem_toList.mpr mem
    rw [Array.toList_pop] at earlier
    exact piece.scanned ((Grammar.Lexer.lexMixed_located ok).tokens.2 _ earlier).2

/-- The document can contain unfinished tokens or syntax errors.
    Every token that the editor retained still has its original range. -/
theorem parsed (path text : String) (n : Nat) (pos : 0 < n) : Row text n ((Document.parse path text).row n) := by
  cases n with
  | zero => contradiction
  | succ i =>
    cases got : lexFrame path text 1 with
    | ok ts => exact Row.lexed got
    | error e => exact Row.recovered (fragment got (i+1))

theorem Row.covering (r : Row text n xs) (has : t ∈ xs) (inside : covers t col) :
    xs.find? (reportAt col) = some t :=
  selected_token inside (fun x mem => (r.source x mem).2.trans (r.source t has).2.symm) r.sorted has

end Position

end ViveProofs.Diagnostics.Editor
