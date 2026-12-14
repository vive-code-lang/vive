-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Catalog
import ViveProofs.CoreSyntax.Delimiter
import ViveProofs.CoreSyntax.Unicode.Sentence
import ViveProofs.Parser.Family.Lines.Text

/-! A physical row's words, catalogue header and cells preserve its
    line boundary before any indexed lookup is generated. -/
namespace ViveProofs.Parser.Family.Lines
open CoreSyntax.Unicode (Sentence)

private theorem sentence (src : Sentence cs ws) (line : '\n' ∉ cs) : Written ws := by
  induction src with
  | eof | comment => simp [Written]
  | gap _ _ ih => exact ih (fun m => line (.tail _ m))
  | left _ ih => exact List.forall_mem_cons.mpr ⟨(by decide : Single "("),ih (fun m => line (.tail _ m))⟩
  | right _ ih => exact List.forall_mem_cons.mpr ⟨(by decide : Single ")"),ih (fun m => line (.tail _ m))⟩
  | word first _ ih =>
    rw [first.split] at line
    simp only [List.mem_append,not_or] at line
    exact List.forall_mem_cons.mpr ⟨line.1,ih line.2⟩

theorem words (h : Single s) : Written (Vive.Source.tokens s) := sentence ((CoreSyntax.Unicode.tokens_iff _).mp rfl) h

theorem Single.memberName (h : Single s) : Single (Vive.Source.memberName s) := by
  unfold Vive.Source.memberName
  split
  · exact h.extract _ _
  · exact h

theorem catalogTokens (h : Single s) : Written (Vive.Source.catalogTokens s.toSubstring) :=
  fun _ m => words h _ (List.mem_of_mem_drop m)

theorem bindCatalogName (h : Written ws) : Written (Vive.Source.bindCatalogName ws) := by
  unfold Vive.Source.bindCatalogName
  split
  · simp only [Written,List.forall_mem_cons] at h ⊢
    exact ⟨h.1,h.2.1.memberName,h.2.2⟩
  · exact h

theorem catalogWords (h : Single s) : Written (Vive.Source.catalogWords s.toSubstring) :=
  bindCatalogName (catalogTokens h)

theorem parts_written (input : Written ws) :
    Written (Vive.Source.codeParts ws).1 ∧ Written (Vive.Source.codeParts ws).2 := by
  unfold Vive.Source.codeParts
  dsimp only
  split
  · apply List.forall_mem_append.mp
    rw [List.take_append_drop]
    exact input
  · rw [CoreSyntax.span_eq]
    apply List.forall_mem_append.mp
    rw [List.takeWhile_append_dropWhile]
    exact input

def FormWritten : Vive.Source.Catalog → Prop
  | .row _ first rest => Written (first :: rest)
  | .layout _ schema => Written schema

theorem form_written (input : Written ws) : FormWritten (Vive.Source.catalog ws) := by
  have tail := (parts_written input).2
  unfold Vive.Source.catalog
  split
  · rename_i h
    rw [h] at tail
    exact (List.forall_mem_cons.mp tail).2
  · rename_i h
    rw [h] at tail
    split
    · exact tail
    · simp [FormWritten,Written]
  · simp [FormWritten,Written]

end ViveProofs.Parser.Family.Lines
