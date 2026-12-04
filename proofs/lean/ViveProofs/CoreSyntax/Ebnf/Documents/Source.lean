-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Index
import ViveProofs.CoreSyntax.File.Position

/-! Capture the ordinary Core lexical stream directly from the
    supplied text, including the final physical line. Each nonempty
    row contributes its words in order. The source reader consumes
    spaces, quoted byte contents, nested types and comments. -/
namespace ViveProofs.CoreSyntax.Ebnf.Documents
open Vive.Source (lineTokens)
open Vive.Source.Rows (Row collectWith)
open Unicode (Sentence)

def visible (r : Row) :=
  let ws := lineTokens r.slice
  if ws = [] then none else some ws

def lines (source : String) := (collectWith source visible {} #[]).toList

inductive Spelling : List Row → List (List String) → Prop where
  | nil : Spelling [] []
  | blank (empty : Sentence r.slice.toString.toList []) (tail : Spelling rs ts) : Spelling (r::rs) ts
  | row (words : Sentence r.slice.toString.toList ws) (ne : ws ≠ []) (tail : Spelling rs ts) :
      Spelling (r::rs) (ws::ts)

def Lexed (source : String) (ws : List (List String)) :=
  ∃ rows stop, File.Document source rows stop ∧ Spelling rows ws

private theorem tokenized (row : File.Authored text r) :
    lineTokens r.slice = ws ↔ Sentence r.slice.toString.toList ws := by
  rw [row.written,File.written,Unicode.tokens_iff]

private theorem selected (rows : ∀ x ∈ (rs : List Row), File.Authored text x) :
    rs.filterMap visible = ts ↔ Spelling rs ts := by
  constructor
  · rintro rfl
    induction rs with
    | nil => exact .nil
    | cons x rs ih =>
      obtain ⟨row,tail⟩ := List.forall_mem_cons.mp rows
      have words := (tokenized row).mp rfl
      by_cases empty : lineTokens x.slice = []
      · simp only [List.filterMap_cons,visible,empty,if_true]
        exact .blank (empty ▸ words) (ih tail)
      · simp only [List.filterMap_cons,visible,if_neg empty]
        exact .row words empty (ih tail)
  · intro h
    induction h with
    | nil => rfl
    | blank empty _ ih =>
      obtain ⟨row,tail⟩ := List.forall_mem_cons.mp rows
      simpa [visible,(tokenized row).mpr empty] using ih tail
    | row words ne _ ih =>
      obtain ⟨r,tail⟩ := List.forall_mem_cons.mp rows
      simp [visible,(tokenized r).mpr words,ne,ih tail]

private theorem capture (h : File.Document text rs stop) : lines text = ts ↔ Spelling rs ts := by
  rw [lines,h.trace.collectWith]
  apply selected
  exact h.authored (Text.Suffix.start _)

theorem lines_iff : lines text = ts ↔ Lexed text ts := by
  constructor
  · intro eq
    obtain ⟨rs,stop,doc⟩ := File.Document.exists text
    exact ⟨rs,stop,doc,(capture doc).mp eq⟩
  · rintro ⟨rs,stop,doc,h⟩
    exact (capture doc).mpr h

end ViveProofs.CoreSyntax.Ebnf.Documents
