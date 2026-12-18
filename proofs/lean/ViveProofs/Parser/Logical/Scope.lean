-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Shapes
import ViveProofs.Parser.Application.Syntax
import ViveProofs.Parser.Expression
import ViveProofs.Parser.Decimal
import ViveProofs.Parser.Terminal
import ViveProofs.Parser.Family.Grammar.Private

/-! Facts needed by the logical EBNF projection. Name and byte classes
    describe the spellings interpreted by physical lowering. Type
    argument separators are checked inside the balanced candidate. -/

namespace ViveProofs.Parser
open Vive.Surface

theorem Applications.Separated.slice (h : Applications.Separated ts.toList) (lo hi) :
    Applications.Separated (Applications.slice ts lo hi) := by
  have fragment : Applications.slice ts lo hi <:+: ts.toList := by
    refine ⟨ts.toList.take lo, (ts.toList.drop lo).drop (hi-lo), ?_⟩
    unfold Applications.slice
    simp only [List.append_assoc,List.take_append_drop]
  intro a b adjacent
  exact h a b (adjacent.trans fragment)

namespace Logical
open Grammar (Rule Rules)
open Grammar.Lexical (vocabulary)
open Shapes

/-- The lexical conditions on a whole mixed input. A reserved token
    can be a legal physical name when introduced by the calling scope. -/
structure LexicalInput (s : Cursor) : Prop where
  names : ∀ tok ∈ s.tokens.toList, Named s tok.text → vocabulary.token "CORE-NAME" tok
  bytes : ∀ tok ∈ s.tokens.toList, Vive.Core.ByteLiterals.quoted tok.text → vocabulary.token "BYTE-STRING" tok
  separated : Applications.Separated s.tokens.toList

open Grammar.Lexer in
private theorem minusTail (h : Lexeme ('-' :: cs)) :
    cs = [] ∨ cs = ['%'] ∨ cs = ['>'] := by
  cases h with
  | name n => exact False.elim ((by unfold Grammar.Lexical.Initial; decide : ¬Grammar.Lexical.Initial '-') n.1)
  | number n => exact False.elim ((by decide : ¬Digit none '-') n.first)
  | quoted q _ => exact False.elim ((by decide : ¬Quote '-') q)
  | punctuation p =>
    cases p with
    | one _ => simp
    | two hit => simp [doubles] at hit; simpa using hit
    | three hit => simp [shift] at hit

private theorem noNegativeCell (tok : Token) (h : tok.text = "<eof>" ∨ Grammar.Lexer.Lexeme tok.text.toList) :
    tok.negativeCell = false := by
  unfold Token.negativeCell
  rcases h with eq | h
  · rw [eq]; decide
  generalize tok.text = w at *
  cases w with | mk cs =>
    cases cs with
    | nil => decide
    | cons c tail =>
      by_cases neg : c = '-'
      · subst c
        rcases minusTail h with rfl | rfl | rfl <;> decide
      · change (c == '-' && _) = false
        simp [neg]

/-- Spellings and type arguments in the surrounding lexical scope. -/
structure Scope (g : Rules) (s : Cursor) : Prop where
  decimals : Decimals s.tokens
  signs : ∀ {u}, Span s u → (token u).negativeCell = false
  labels : ∀ {u}, Span s u → (token u).operandName = token u
  names : ∀ {u}, Span s u → Named u (token u).text → vocabulary.token "CORE-NAME" (token u)
  bytes : ∀ {u}, Span s u → Vive.Core.ByteLiterals.quoted (token u).text → vocabulary.token "BYTE-STRING" (token u)
  args : ∀ {root u stop}, Span s u → Applications.Candidate root u stop → AngleSyntax g spec u {u with pos := stop}

theorem Scope.next (h : Scope g s) (before : Span s t) : Scope g t :=
  ⟨before.tokens.symm ▸ h.decimals, fun a => h.signs (before.trans a), fun a => h.labels (before.trans a),
    fun a => h.names (before.trans a), fun a => h.bytes (before.trans a),
    fun a => h.args (before.trans a)⟩

theorem Scope.advance (h : Scope g s) : Scope g (Parser.advance s) := h.next .advance

theorem Scope.of_lex (scanned : lex path text line = .ok s.tokens) (lexical : LexicalInput s)
    (forms : Applications.ArgumentForms g) : Scope g s := by
  have member {u} (span : Span s u) : token u ∈ s.tokens.toList := by
    have last : Terminal u.tokens := span.tokens.symm ▸ lex_terminal scanned
    rw [←span.tokens]
    exact last.member
  refine ⟨lex_decimals scanned, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun span => noNegativeCell _ (Grammar.Lexer.lex_member scanned (member span))
  · intro u span
    exact operandName_self _ (Family.private_inaccessible (Grammar.Lexer.lex_member scanned (member span)))
  · intro u span n
    exact lexical.names _ (member span) (span.named.mp n)
  · exact fun span => lexical.bytes _ (member span)
  · intro root u stop span h
    obtain ⟨next,inside,_⟩ := h.extent
    have move : Span u {u with pos := stop} := ⟨rfl,Nat.le_of_lt next⟩
    apply AngleSyntax.of_slice move (Nat.le_of_lt inside)
    have separated : Applications.Separated u.tokens.toList := by simpa only [span.tokens] using lexical.separated
    exact h.lexed_grammar forms (separated.slice _ _) (span.tokens.symm ▸ scanned)

namespace Shapes

def Yields (g : Rules) (p : ReadRule α) (shape : Cursor → Cursor → Prop) :=
  ∀ {s x t}, Scope g s → p s x t → Span s t ∧ shape s t

def Produces (g : Rules) (p : ReadRule α) (r : Rule) := Yields g p (AngleSyntax g r)

structure Children (g : Rules) (child : ExprRule) : Prop where
  chain : ∀ k, 0 < k → Yields g (child k) (Chain g k)

theorem Children.full (read : Children g child) (forms : Grammar.Angles.Supplies g shapes) :
    Produces g (child 1) value := by
  intro s x t scope h
  obtain ⟨span,tree⟩ := read.chain 1 (by decide) scope h
  exact ⟨span,tree.syntax forms⟩

end Shapes
end Logical
end ViveProofs.Parser
