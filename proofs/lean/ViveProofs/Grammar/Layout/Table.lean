-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Rules

namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

/-- Spell the physical tokens and the line breaks at the brackets. -/
def tableLines (mode : Mode) (prev : Token) : List Token → List Token
  | [] => []
  | t :: xs =>
    let tail := t :: tableLines (within mode t) t xs
    if prev.line = t.line then tail else gap mode prev t ++ tail

/-- The header and items stop at the depth of the outer bracket. -/
inductive TableItems : Nat → List Token → Prop
  | done : TableItems 1 []
  | cons (step : within (.table d) t = .table e) (tail : TableItems e xs) :
      TableItems d (t :: xs)

/-- Through the matching close, a table contributes its located tokens and
    outer bracket boundaries. Its suffix resumes the opening line's stack. -/
theorem Rows.table (h : Rows prev levels (.table d) (cells ++ close :: rest) ys)
    (items : TableItems d cells) (closed : close.text = "]") :
    ∃ tail, Rows close levels (.row 0) rest tail ∧
      ys = tableLines (.table d) prev (cells ++ [close]) ++ tail := by
  induction items generalizing prev ys with
  | done =>
    cases h with
    | same _ eq tail =>
      simp [within,closed] at tail
      exact ⟨_,tail,by simp [tableLines,eq]⟩
    | continued _ later _ tail =>
      simp [within,closed] at tail
      exact ⟨_,tail,by simp [tableLines,Nat.ne_of_lt later]⟩
    | next _ _ outside _ _ => cases outside
  | cons step _ ih =>
    cases h with
    | same _ eq tail =>
      rw [step] at tail
      obtain ⟨_,rest,rfl⟩ := ih tail
      exact ⟨_,rest,by simp [tableLines,step,eq]⟩
    | continued _ later _ tail =>
      rw [step] at tail
      obtain ⟨_,rest,rfl⟩ := ih tail
      exact ⟨_,rest,by simp [tableLines,step,Nat.ne_of_lt later]⟩
    | next _ _ outside _ _ => cases outside

end ViveProofs.Grammar.Layout
