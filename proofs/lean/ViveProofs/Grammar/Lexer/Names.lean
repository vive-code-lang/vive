-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Matching

/-! A leading name or keyword consumes the maximal ASCII identifier
    spelling under S-LEX-001. Keyword recognition is a later decision. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

def identifier (c : Char) := c.isAlphanum || c == '_'

theorem identifier_iff (c : Char) : identifier c ↔ Lexical.Subsequent c false := by
  simpa [identifier] using Lexical.subsequent_iff c false

/-- Only the first byte remains to check after taking a maximal identifier tail. -/
theorem valid_head (h : Suffix s i cs) :
    letter (byteAt s i) = Vive.Identifier.valid (String.mk (cs.takeWhile identifier)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Lexical.name_iff]
  cases cs with
  | nil => rw [h.eof]; change letter 0 = true ↔ False; decide
  | cons c cs =>
    rw [h.byte,lead_letter,List.takeWhile_cons]
    split
    · exact ⟨fun first => ⟨first, fun x m =>
        (identifier_iff x).mp (List.all_eq_true.mp List.all_takeWhile x m)⟩,And.left⟩
    · next no => exact ⟨fun first => no ((identifier_iff c).mpr (.inl first)),False.elim⟩

private theorem continued (c : Char) : (letter (lead c) || digit (lead c)) = identifier c := by
  apply Bool.eq_iff_iff.mpr
  simp [Bool.or_eq_true,lead_letter,lead_digit,identifier_iff,Lexical.Subsequent,Digit]

private theorem subsequent_plain (h : Lexical.Subsequent c false) : Plain c := by
  rcases h with h | h | ⟨no, _⟩
  · exact initial_plain h
  · exact Digit.plain (pre := none) (.inl h)
  · contradiction

def Name (token : List Char) := Lexical.Name (String.mk token)

theorem Name.plain (h : Name token) : Run Plain token := by
  cases token with
  | nil => contradiction
  | cons c cs =>
    exact List.forall_mem_cons.mpr ⟨initial_plain h.1, fun _ mem => subsequent_plain (h.2 _ mem)⟩

theorem nameEnd_longest (i : Offset start) (h : Suffix s i.val cs) :
    Longest (Run (fun c => Lexical.Subsequent c false)) cs (cs.takeWhile identifier) (cs.dropWhile identifier) ∧
      (nameEnd s i).val = i.val + width (cs.takeWhile identifier) := by
  induction cs generalizing i with
  | nil =>
    rw [nameEnd,dif_neg (by simp [h.empty])]
    exact ⟨Longest.empty (by simp [Run]),rfl⟩
  | cons c cs ih =>
    rw [nameEnd,dif_pos h.inside,h.getByte]
    dsimp only
    rw [continued,List.takeWhile_cons,List.dropWhile_cons]
    split
    · next hit =>
      have valid := (identifier_iff c).mp hit
      have small := (subsequent_plain valid).1
      obtain ⟨best,stop⟩ := ih (i.add 1) (h.forward small)
      refine ⟨Run.prepend best valid, ?_⟩
      rw [stop,width_cons,small.size,←Nat.add_assoc]; rfl
    · next miss => exact ⟨Run.stop (mt (identifier_iff c).mpr miss),rfl⟩

theorem name_longest (h : Suffix s pos (c :: cs)) (first : Lexical.Initial c) :
    Recognized Name (c :: cs) (word s pos (s.getUtf8Byte pos h.inside)) := by
  have small := initial_ascii first
  obtain ⟨best, end_⟩ := nameEnd_longest (Offset.first pos) (h.forward small)
  have longest : Longest Name (c :: cs) (c :: cs.takeWhile identifier) (cs.dropWhile identifier) :=
    best.prepend ⟨first, best.valid⟩ (fun _ _ _ v => v.2)
  rw [h.getByte, word]
  dsimp only
  rw [if_pos ((lead_letter c).mpr first)]
  apply longest.recognized h
  rw [end_,width_cons,small.size,←Nat.add_assoc]; rfl

end ViveProofs.Grammar.Lexer
