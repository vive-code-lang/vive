-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands.Words
import ViveProofs.Parser.Cursor

/-! Recursive group and separator rules for physical arguments. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

abbrev Relation (α : Type) := Cursor → α → Cursor → Prop

/-- The word group is contextual and introduces a nested list only
    when the following token opens that list. -/
def Grouped (s : Cursor) := (token s).text = "group" ∧ (token s 1).text = "("

inductive Stage where
  | list
  | item
  | tail

/-- Parenthesized argument lists consist of zero or more comma-separated
    entries. A nested group emits its arguments between two physical
    delimiter symbols. Each plain entry uses the caller's operand rule. -/
inductive Arguments (symbol : String → α) (operand : Relation α) : Stage → Relation (List α)
  | empty (left : (token s).text = "(") (right : (token (advance s)).text = ")") :
      Arguments symbol operand .list s [] (advance (advance s))
  | nonempty (left : (token s).text = "(") (more : (token (advance s)).text ≠ ")")
      (items : Arguments symbol operand .item (advance s) xs t) : Arguments symbol operand .list s xs t
  | single (plain : ¬Grouped s) (value : operand s x u) (tail : Arguments symbol operand .tail u xs t) :
      Arguments symbol operand .item s (x :: xs) t
  | group (grouped : Grouped s) (inside : Arguments symbol operand .list (advance s) xs u)
      (tail : Arguments symbol operand .tail u ys t) :
      Arguments symbol operand .item s (symbol "(" :: xs ++ symbol ")" :: ys) t
  | close (right : (token s).text = ")") : Arguments symbol operand .tail s [] (advance s)
  | comma (comma : (token s).text = ",") (items : Arguments symbol operand .item (advance s) xs t) :
      Arguments symbol operand .tail s xs t

theorem Arguments.map (h : Arguments symbol p stage s xs t)
    (atom : ∀ a x b, p a x b → q a x b) : Arguments symbol q stage s xs t := by
  induction h with
  | empty a b => exact .empty a b
  | nonempty a b _ ih => exact .nonempty a b ih
  | single ok read _ ih => exact .single ok (atom _ _ _ read) ih
  | group ok _ _ inside tail => exact .group ok inside tail
  | close h => exact .close h
  | comma h _ ih => exact .comma h ih

theorem Arguments.congr (same : ∀ a x b, p a x b ↔ q a x b) :
    Arguments symbol p stage s xs t ↔ Arguments symbol q stage s xs t :=
  ⟨fun h => h.map (fun a x b => (same a x b).mp), fun h => h.map (fun a x b => (same a x b).mpr)⟩

theorem Arguments.progress (h : Arguments symbol operand stage s xs t)
    (advanceOperand : ∀ a x b, operand a x b → Span a b) : Span s t ∧ s.pos < t.pos := by
  induction h with
  | empty => exact ⟨Span.advance.trans Span.advance, by simp [advance]; omega⟩
  | close => exact ⟨Span.advance, Nat.lt_succ_self _⟩
  | comma _ _ ih | nonempty _ _ _ ih =>
    exact ⟨Span.advance.trans ih.1, Nat.lt_trans (Nat.lt_succ_self _) ih.2⟩
  | single _ read _ ih =>
    have h := advanceOperand _ _ _ read
    exact ⟨h.trans ih.1, Nat.lt_of_le_of_lt h.forward ih.2⟩
  | group _ _ _ inner tail =>
    exact ⟨(Span.advance.trans inner.1).trans tail.1, Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans inner.2 tail.2)⟩

/-- Transfer a list derivation to another operand relation while
    carrying a source invariant through delimiters and operand reads. -/
theorem Arguments.transfer {inv : Cursor → Prop} (h : Arguments symbol p stage s xs t) (initial : inv s)
    (delimiter : ∀ s, inv s → (token s).text ≠ "<eof>" → inv (advance s))
    (atom : ∀ s x t, inv s → p s x t → q s x t ∧ inv t) :
    Arguments symbol q stage s xs t ∧ inv t := by
  induction h with
  | empty a b =>
    exact ⟨.empty a b, delimiter _ (delimiter _ initial (by rw [a]; decide)) (by rw [b]; decide)⟩
  | nonempty a b _ ih =>
    obtain ⟨parts,kept⟩ := ih (delimiter _ initial (by rw [a]; decide))
    exact ⟨.nonempty a b parts,kept⟩
  | single ok read _ ih =>
    obtain ⟨value,valid⟩ := atom _ _ _ initial read
    obtain ⟨tail,kept⟩ := ih valid
    exact ⟨.single ok value tail,kept⟩
  | group ok _ _ inner rest =>
    obtain ⟨inside,valid⟩ := inner (delimiter _ initial (by rw [ok.1]; decide))
    obtain ⟨tail,kept⟩ := rest valid
    exact ⟨.group ok inside tail,kept⟩
  | close h => exact ⟨.close h,delimiter _ initial (by rw [h]; decide)⟩
  | comma h _ ih =>
    obtain ⟨parts,kept⟩ := ih (delimiter _ initial (by rw [h]; decide))
    exact ⟨.comma h parts,kept⟩

end ViveProofs.Parser.Operands
