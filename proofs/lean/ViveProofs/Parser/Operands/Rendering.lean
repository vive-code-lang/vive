-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Rules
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

private theorem opens (text : String) : (text.front == '`') ↔ text.toList.head? = some '`' := by
  have head : text.front = text.toList.head?.getD default := (Text.Suffix.start text).get
  rw [head]
  cases text.toList <;> simp [beq_iff_eq]

theorem symbol_eq (t : Token) : (Frame.symbolText t).toList = spelling t := by
  unfold Frame.symbolText spelling
  simp only [opens]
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
theorem quoted {t : Token} (h : Lexeme true t.text.toList) (q : t.text.toList.head? = some '`') :
    t.text.toList = '`' :: (Frame.symbolText t).toList ++ ['`'] := by
  cases eq : t.text.toList with
  | nil => rw [eq] at q; contradiction
  | cons c cs =>
    simp only [eq, List.head?_cons, Option.some.injEq] at q
    subst c
    rw [eq, Lexeme.quote_tail rfl (by decide)] at h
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

end ViveProofs.Parser.Operands
