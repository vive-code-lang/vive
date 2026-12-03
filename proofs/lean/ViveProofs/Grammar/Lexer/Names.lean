-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Matching

/-! A leading name or keyword consumes the maximal ASCII identifier
    spelling under S-LEX-001. Keyword recognition is a later decision. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

private def continuation (c : Char) := Lexical.Subsequent c false

private theorem continued (c : Char) : (letter (lead c) || digit (lead c)) ↔ continuation c := by
  simp [Bool.or_eq_true, lead_letter, lead_digit, continuation, Lexical.Subsequent, Digit]

private theorem subsequent_plain (h : continuation c) : Plain c := by
  rcases h with h | h | ⟨no, _⟩
  · exact initial_plain h
  · exact Digit.plain (hex := false) (.inl h)
  · contradiction

def Name (token : List Char) := Lexical.Name (String.mk token)

theorem Name.plain (h : Name token) : Run Plain token := by
  cases token with
  | nil => contradiction
  | cons c cs =>
    exact List.forall_mem_cons.mpr ⟨initial_plain h.1, fun _ mem => subsequent_plain (h.2 _ mem)⟩

private theorem nameEnd_longest (i : Offset start) (h : Suffix s i.val cs) :
    ∃ token rest, Longest (Run continuation) cs token rest ∧ (nameEnd s i).val = i.val + width token := by
  induction cs generalizing i with
  | nil =>
    refine ⟨[], [], Longest.empty (by simp [Run]), ?_⟩
    rw [nameEnd, dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _)]
    rfl
  | cons c cs ih =>
    rw [nameEnd, dif_pos h.inside, h.getByte]
    dsimp only
    split
    · rename_i hit
      have small := (subsequent_plain ((continued c).mp hit)).1
      obtain ⟨w, tail, best, end_⟩ := ih (i.add 1) (h.forward small)
      refine ⟨c :: w, tail, Run.prepend best ((continued c).mp hit), ?_⟩
      rw [end_, width_cons, small.size, ←Nat.add_assoc]
      rfl
    · rename_i miss
      exact ⟨[], _, Run.stop (fun v => miss ((continued c).mpr v)), rfl⟩

theorem name_longest (h : Suffix s pos (c :: cs)) (first : Lexical.Initial c) :
    Recognized Name (c :: cs) (word s mode pos (s.getUtf8Byte pos h.inside)) := by
  have small := initial_ascii first
  obtain ⟨w, tail, best, end_⟩ := nameEnd_longest (Offset.first pos) (h.forward small)
  have longest : Longest Name (c :: cs) (c :: w) tail :=
    best.prepend ⟨first, best.valid⟩ (fun _ _ _ v => v.2)
  rw [h.getByte, word]
  dsimp only
  rw [if_pos ((lead_letter c).mpr first)]
  apply longest.recognized h
  rw [end_, width_cons, small.size, ←Nat.add_assoc]
  rfl

end ViveProofs.Grammar.Lexer
