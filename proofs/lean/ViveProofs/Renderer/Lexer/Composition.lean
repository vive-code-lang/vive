-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Lexer.Boundary

/-! Compose individually tokenized spellings at safe boundaries
    without rebuilding an enclosing worker’s lexical derivation. -/
namespace ViveProofs.Renderer.Lexer
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

/-- A character that cannot complete a longer C punctuator. -/
def clear (c : Char) :=
  !(outside ++ pairTokens ++ assigned).any (fun code => code.toList.getLast? == some c)

private theorem no_pair (h : clear c) : p ++ String.singleton c ∉ outside ++ pairTokens ++ assigned := by
  intro hit
  have end_ : (p ++ String.singleton c).toList.getLast? = some c := by
    change (p.toList ++ [c]).getLast? = some c
    simp
  unfold clear at h
  have k : (outside ++ pairTokens ++ assigned).any (fun code => code.toList.getLast? == some c) = true :=
    List.any_eq_true.mpr ⟨_,hit,beq_iff_eq.mpr end_⟩
  rw [k] at h
  contradiction

theorem symbol_before (h : clear c) : Boundary (some (.symbol s)) (some c) := by
  have bad := no_pair (p := s) h
  simp only [List.mem_append,not_or] at bad
  simp [Boundary,stays,bad.1.1,bad.1.2,bad.2]

theorem clear_name (h : continuesName c) : clear c := by
  have table : ∀ code ∈ outside ++ pairTokens ++ assigned, code.toList.getLast?.any continuesName = false := by decide
  unfold clear
  rw [Bool.not_eq_true',List.any_eq_false]
  intro code mem
  have := table code mem
  by_cases bc : code.toList.getLast? = some c
  · rw [bc] at this
    simp [h] at this
  · simpa only [beq_iff_eq] using bc

/-- A following separator that terminates every token class. -/
def reset (c : Char) := !continuesName c && c != '.' && clear c

theorem separated (prev : Option Token) (h : reset c) : Boundary prev (some c) := by
  simp only [reset,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at h
  cases prev with
  | none => rfl
  | some t =>
    cases t with
    | symbol s => exact symbol_before h.2
    | name | number | unsigned => simp [Boundary,stays,h.1.1,h.1.2]

theorem Lexed.spaced (left : Lexed a xs) (right : Lexed b ys) : Lexed (a ++ " " ++ b) (xs ++ ys) := by
  have following := separated xs.getLast? (c := ' ') (by decide)
  have first := Segment.extend left (extra := ' ' :: b.toList) following
  have last : Segment (' ' :: b.toList) ys [] := .next (.white (.inl rfl)) right
  change Segment ((a.toList ++ [' ']) ++ b.toList) _ _
  rw [List.append_assoc]
  exact first.append last

theorem name (valid : Grammar.Lexical.Name s) : Lexed s [.name s] := by
  have k := Piece.segment (.name valid (tail := []) stops_nil)
  rw [List.append_nil] at k
  exact k

theorem number (n : Nat) : Lexed (toString n) [.number n] := by
  have k := Piece.segment (.numeral (Wire.Numeral.rendered n) (.plain (tail := []) stops_nil))
  rw [List.append_nil] at k
  exact k

end ViveProofs.Renderer.Lexer
