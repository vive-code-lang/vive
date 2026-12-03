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
    | name | number | unsignedInt | unsigned => simp [Boundary,stays,h.1.1,h.1.2]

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

/-- A punctuator that cannot begin a longer compound token. -/
def closed (c : Char) := !(outside ++ pairTokens ++ assigned).any (fun code => code.toList.head? == some c)

private theorem no_extension (h : closed c) (d : Char) :
    String.singleton c ++ String.singleton d ∉ outside ++ pairTokens ++ assigned := by
  intro hit
  have yes : (outside ++ pairTokens ++ assigned).any (fun code => code.toList.head? == some c) = true :=
    List.any_eq_true.mpr ⟨_,hit,beq_iff_eq.mpr rfl⟩
  unfold closed at h
  rw [yes] at h
  contradiction

theorem followed (ok : closed c) : Boundary (some (.symbol (String.singleton c))) next_ := by
  cases next_ with
  | none => rfl
  | some d =>
    have bad := no_extension ok d
    simp only [List.mem_append,not_or] at bad
    simp [Boundary,stays,bad.1.1,bad.1.2,bad.2]

theorem Lexed.followed (left : Lexed a xs) (right : Lexed b ys)
    (at_ : xs.getLast? = some (.symbol (String.singleton c))) (ok : closed c) : Lexed (a++b) (xs++ys) :=
  left.append right (by rw [at_]; exact Lexer.followed ok)

theorem Lexed.group (inside : Lexed src ts) :
    Lexed ("(" ++ src ++ ")") (.symbol "(" :: ts ++ [.symbol ")"]) := by
  have first : Lexed "(" [.symbol "("] := tokenize_iff.mp rfl
  have before := first.followed inside (c := '(') rfl (by decide)
  exact before.append (tokenize_iff.mp rfl) (separated _ (c := ')') (by decide))

theorem Lexed.operator (first : Lexed left ts) (middle : Lexed op [.symbol op]) (second : Lexed right us) :
    Lexed (left ++ " " ++ op ++ " " ++ right) (ts ++ .symbol op :: us) := by
  simpa using (first.spaced middle).spaced second

end ViveProofs.Renderer.Lexer
