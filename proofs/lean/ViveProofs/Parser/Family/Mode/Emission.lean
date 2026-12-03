-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Mode.Selected
import ViveProofs.Parser.Family.Assembly.Literal

/-! The prepass's textual substitution and the full source renderer
    identify exactly the same arithmetic directives. A literal or
    explicitly interpolated assembly row retains its pipe marker. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (expandLine)
open Vive.Surface.Frame.Substitution (instantiate)
open Diagnostics.Substitution (identifier scan_eq fold_text)
open Assembly (Payload Pipe Aligned pipe_iff marked regular_eq)

namespace Mode

private theorem starts (set_ : Selects src m) : src.toList.head? = some 'a' := by
  obtain ⟨rest,text,_⟩ := set_.1
  exact congrArg List.head? text

private theorem pipe_head (p : Pipe src) :
    src.toList.head? ≠ some 'a' ∧ src.toList.head? ≠ some '{' ∧ src.toList.takeWhile identifier = [] := by
  obtain ⟨_,at_⟩ := p
  cases e : src.toList with
  | nil => simp
  | cons c cs =>
    rw [e] at at_
    have head_ : c.isWhitespace ∨ c = '|' := by
      by_cases space : c.isWhitespace
      · exact .inl space
      simp [space] at at_
      exact .inr at_.1
    have conditions : c ≠ 'a' ∧ c ≠ '{' ∧ identifier c = false := by
      simp only [Char.isWhitespace,Bool.or_eq_true,decide_eq_true_eq] at head_
      rcases head_ with (((rfl|rfl)|rfl)|rfl)|rfl <;> decide
    simp [conditions]

theorem skip (pipe_ : Pipe src) : ¬ Selects src mode := fun h => (pipe_head pipe_).1 (starts h)

private theorem masked (pipe_ : Pipe src) : ¬ Selects (String.mk (rendered env src.toList)) mode := by
  intro bad
  rcases leading (starts bad) with brace | ⟨ne,_⟩
  · exact (pipe_head pipe_).2.1 brace
  · exact ne (pipe_head pipe_).2.2

private theorem ordinary :
    Selects (instantiate o row n env "").text mode ↔ Selects (String.mk (rendered env (row.drop n).toList)) mode := by
  unfold instantiate
  dsimp only
  split
  next literal =>
    have pipe_ := (pipe_iff _).mp literal
    change Selects (row.drop n) mode ↔ _
    exact iff_of_false (skip pipe_) (masked pipe_)
  next =>
    rw [scan_eq]
    have eq (origin : Vive.Surface.Frame.ExpandedRow) (empty : origin.text = "") :
        (List.foldl Diagnostics.Substitution.emit origin (Diagnostics.Substitution.parts env (row.drop n).data)).text =
          String.mk (rendered env (row.drop n).toList) := by
      apply String.ext
      rw [fold_text,empty]
      rfl
    rw [eq _ rfl]

theorem emission_iff (valid : Aligned row n) :
    Selects (String.mk (rendered env (row.toList.drop n))) m ↔
      ∃ out, expandLine file o row n env "" = .ok out ∧ Selects out.text m := by
  rw [←show (row.drop n).toList = row.toList.drop n from Text.drop_eq ..]
  by_cases asm : ∃ raw, Payload row raw
  · obtain ⟨raw,h⟩ := asm
    refine iff_of_false (masked (h.pipe.drop (valid h.pipe))) ?_
    rintro ⟨r,got,sel⟩
    exact skip (marked h got) sel
  · have plain : Assembly.PlainRow row := fun _ h => asm ⟨_,h⟩
    simp [regular_eq plain,ordinary]

end Mode

end ViveProofs.Parser.Family
