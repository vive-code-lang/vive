-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Rules
import Vive.Surface.Frame.Operands.Argument
import ViveProofs.Text.Pattern
import ViveProofs.Text.Suffix
import ViveProofs.Grammar.Lexer.Lexeme

/-! Exact scalar spellings of the pieces of a compound operand. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

open Grammar.Lexer (Lexeme QuoteTail)

/-- A backtick removes the two delimiter positions. Its enclosed
    backslashes and raw Unicode scalars remain part of the symbol. -/
def spelling (t : Token) :=
  if t.text.toList.head? = some '`' then t.text.toList.tail.dropLast else t.text.toList

private theorem drop_one (h : text.toList = c :: cs) : (text : String).drop 1 = String.mk cs := by
  have at_ := Text.Suffix.start text
  rw [h] at at_
  have rest := at_.next_tail
  have window := (show Text.Suffix text (text.next 0).byteIdx (cs ++ []) by simpa using rest).extract
  have size : text.utf8ByteSize = (text.next 0).byteIdx + Text.width cs := rest.size
  rw [←size] at window
  rw [String.drop, at_.drop_one]
  exact window

theorem symbol_eq (t : Token) : (Frame.symbolText t).toList = spelling t := by
  unfold Frame.symbolText Token.unquoted spelling
  simp only [Text.front_iff _ '`' (by decide)]
  split
  · rename_i yes
    cases eq : t.text.toList with
    | nil => rw [eq] at yes; contradiction
    | cons c cs =>
      rw [drop_one eq, Text.dropRight, List.dropLast_eq_take]
      rfl
  · rfl

private theorem ends (h : QuoteTail c esc cs) : ∃ before, cs = before ++ [c] := by
  induction h with
  | close => exact ⟨[], rfl⟩
  | plain _ _ _ _ ih | slash _ ih | escaped _ _ ih =>
    obtain ⟨_,rfl⟩ := ih
    exact ⟨_ :: _, rfl⟩

/-- For every mixed lexeme that begins with a backtick, the exact
    physical symbol text lies between the two matched delimiters. -/
theorem quoted {t : Token} (h : Lexeme t.text.toList) (q : t.text.toList.head? = some '`') :
    t.text.toList = '`' :: (Frame.symbolText t).toList ++ ['`'] := by
  cases eq : t.text.toList with
  | nil => rw [eq] at q; contradiction
  | cons c cs =>
    simp only [eq, List.head?_cons, Option.some.injEq] at q
    subst c
    rw [eq, Lexeme.quote_tail (by decide)] at h
    obtain ⟨_,rfl⟩ := ends h
    rw [symbol_eq, spelling, eq]
    simp

private theorem append_chars (a b : String) : (a ++ b).toList = a.toList ++ b.toList := rfl

theorem render_eq (xs : List Token) : (render xs).toList = xs.flatMap spelling := by
  have go : ∀ acc : String, ((xs.map Frame.symbolText).foldl (· ++ ·) acc).toList =
      acc.toList ++ xs.flatMap spelling := by
    induction xs with
    | nil => simp
    | cons x xs ih => intro a; rw [List.map_cons, List.foldl_cons, ih, append_chars, symbol_eq, List.append_assoc, List.flatMap_cons]
  exact go ""

private theorem back (word : String) : word.back = word.toList.getLast?.getD default := by
  cases e : word.toList.getLast? with
  | none =>
    have h : word = "" := congrArg String.mk (List.getLast?_eq_none_iff.mp e)
    rw [h]
    rfl
  | some c =>
    obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp e
    have h : Text.Suffix word (Text.width xs) [c] := ⟨xs,congrArg String.mk eq,rfl⟩
    rw [String.back,String.endPos,←h.tail.empty,h.prev,h.get]
    rfl

private theorem closes_split {word base rest : String} (h : word.splitOn "[" = [base,rest]) :
    (word.back == ']') = rest.endsWith "]" := by
  rw [Bool.eq_iff_iff,beq_iff_eq,Text.Pattern.two h,back,Text.endsWith_iff]
  change (base.toList ++ ['['] ++ rest.toList).getLast?.getD default = ']' ↔
    ∃ xs, rest.toList = xs ++ [']']
  rw [←List.getLast?_eq_some_iff,List.getLast?_append,List.getLast?_append]
  cases rest.toList.getLast? <;> simp

/-- Checking the last scalar first preserves the printed operand grammar,
    including empty, malformed and Unicode names. -/
theorem windowParts?_iff (word base : String) (coords : List String) :
    Frame.windowParts? word = some (base,coords) ↔
    ∃ rest, word.splitOn "[" = [base,rest] ∧ rest.endsWith "]" ∧
      (rest.dropRight 1).splitOn "," = coords := by
  unfold Frame.windowParts?
  rcases h : word.splitOn "[" with _ | ⟨b, _ | ⟨rest, _ | ⟨x,xs⟩⟩⟩
  all_goals simp [and_assoc, -beq_iff_eq]
  rw [closes_split h]
  cases e : rest.endsWith "]" <;> simp [guard, failure, e]

end ViveProofs.Parser.Operands
