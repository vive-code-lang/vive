-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Rules

namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

/-- Spell the physical tokens and the line breaks at the brackets. -/
def tableLines (prev : Token) : List Token → List Token
  | [] => []
  | t :: xs =>
    let tail := t :: tableLines t xs
    if prev.line = t.line then tail else boundary prev t ++ tail

/-- Through the first closing bracket, a table contributes exactly
    its located tokens and bracket boundaries. Its suffix resumes the entire
    indentation stack from the opening line. -/
theorem Rows.table (h : Rows prev levels true (cells ++ close :: rest) ys)
    (before : ∀ t ∈ cells, t.text ≠ "]") (closed : close.text = "]") :
    ∃ tail, Rows close levels false rest tail ∧ ys = tableLines prev (cells ++ [close]) ++ tail := by
  induction cells generalizing prev ys with
  | nil =>
    cases h with
    | same _ eq tail =>
      simp only [within,closed,bne_self_eq_false,Bool.and_false] at tail
      exact ⟨_,tail,by simp [tableLines,eq]⟩
    | continued _ later _ tail =>
      simp only [within,closed,bne_self_eq_false,Bool.and_false] at tail
      exact ⟨_,tail,by simp [tableLines,Nat.ne_of_lt later]⟩
    | next _ _ outside _ _ => cases outside
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at before
    cases h with
    | same _ eq tail =>
      have inside : within true a = true := by simp [within,before.1]
      rw [inside] at tail
      obtain ⟨_,rest,rfl⟩ := ih tail before.2
      exact ⟨_,rest,by simp [tableLines,eq]⟩
    | continued _ later _ tail =>
      have inside : within true a = true := by simp [within,before.1]
      rw [inside] at tail
      obtain ⟨_,rest,rfl⟩ := ih tail before.2
      exact ⟨_,rest,by simp [tableLines,Nat.ne_of_lt later]⟩
    | next _ _ outside _ _ => cases outside

end ViveProofs.Grammar.Layout
