-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Shapes
import ViveProofs.Parser.Application.Syntax
import ViveProofs.Parser.WholeBody

/-! Facts needed by the logical EBNF projection. Name and byte classes
    describe the spellings interpreted by physical lowering. Type
    argument separators are checked inside the balanced candidate.
    A spawned task refers to the ordinary block grammar. -/

namespace ViveProofs.Parser
open Vive.Surface

theorem Terminal.member (h : Terminal s.tokens) : token s i ∈ s.tokens.toList := by
  unfold token
  cases hit : s.tokens[s.pos+i]? with
  | some t => exact Array.mem_toList.mpr (Array.mem_of_getElem? hit)
  | none =>
    rw [Array.back!_eq_back?]
    cases last : s.tokens.back? with
    | some t => exact Array.mem_toList.mpr (Array.mem_of_getElem? last)
    | none => have empty := h.last; simp [last] at empty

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
  bytes : ∀ tok ∈ s.tokens.toList, tok.text.startsWith "\"" → vocabulary.token "BYTE-STRING" tok
  separated : Applications.Separated s.tokens.toList

def SpawnForm (g : Rules) (body : BlockRule) (s : Cursor) :=
  ∀ {b t}, keyword s = "spawn" → Named (advance s) (token (advance s)).text →
    body (advance (advance s)) b t →
      Span (advance (advance s)) t ∧ validName (token (advance s)).text ∧
      AngleSyntax g (.ref "block") (advance (advance s)) t

/-- Conditions introduced by the surrounding lexical scope. The general
    form allows a proof for the specific specialized prefixes that occur
    within it and a syntax judgment for each spawned body. -/
structure Scope (g : Rules) (body : BlockRule) (s : Cursor) : Prop where
  decimals : Decimals s.tokens
  names : ∀ {u}, Span s u → Named u (token u).text → vocabulary.token "CORE-NAME" (token u)
  bytes : ∀ {u}, Span s u → (token u).text.startsWith "\"" → vocabulary.token "BYTE-STRING" (token u)
  args : ∀ {u stop}, Span s u → Applications.Candidate u stop → AngleSyntax g spec u {u with pos := stop}
  spawned : ∀ {u}, Span s u → SpawnForm g body u

theorem Scope.next (h : Scope g body s) (before : Span s t) : Scope g body t :=
  ⟨before.tokens.symm ▸ h.decimals, fun a => h.names (before.trans a), fun a => h.bytes (before.trans a),
    fun a => h.args (before.trans a),fun a => h.spawned (before.trans a)⟩

theorem Scope.advance (h : Scope g body s) : Scope g body (Parser.advance s) := h.next .advance

theorem Scope.of_mixed (scanned : lexMixed path text line = .ok s.tokens) (lexical : LexicalInput s)
    (forms : Applications.ArgumentForms g) (spawned : ∀ {u}, Span s u → SpawnForm g body u) : Scope g body s := by
  have member {u} (span : Span s u) : token u ∈ s.tokens.toList := by
    have last : Terminal u.tokens := span.tokens.symm ▸ mixed_terminal scanned
    rw [←span.tokens]
    exact last.member
  refine ⟨lexMixed_decimals scanned, ?_, ?_, ?_, spawned⟩
  · intro u span n
    exact lexical.names _ (member span) (by simpa [Named,span.names] using n)
  · exact fun span => lexical.bytes _ (member span)
  · intro u stop span h
    obtain ⟨next,inside,_⟩ := h.call
    have move : Span u {u with pos := stop} := ⟨rfl,Nat.le_of_lt next⟩
    apply AngleSyntax.of_slice move (Nat.le_of_lt inside)
    have separated : Applications.Separated u.tokens.toList := by simpa only [span.tokens] using lexical.separated
    exact h.lexed_grammar forms (separated.slice _ _) (span.tokens.symm ▸ scanned)

/-- A frame whose tokens contain no unshadowed `spawn` needs no premise
    about the grammar of a spawned block. -/
def NoSpawn (s : Cursor) := ∀ tok ∈ s.tokens.toList, tok.text = "spawn" → s.hasPlace tok.text

theorem NoSpawn.form (h : NoSpawn s) (input : Terminal s.tokens) (span : Span s u) : SpawnForm g body u := by
  intro _ _ kw _ _
  have text := keyword_text kw (by decide)
  have last : Terminal u.tokens := span.tokens.symm ▸ input
  have old : token u ∈ s.tokens.toList := span.tokens ▸ last.member
  have shadow := h _ old text
  rw [←span.names] at shadow
  simp [keyword,shadow] at kw

namespace Shapes

def Yields (g : Rules) (body : BlockRule) (p : ReadRule α) (shape : Cursor → Cursor → Prop) :=
  ∀ {s x t}, Scope g body s → p s x t → Span s t ∧ shape s t

def Produces (g : Rules) (body : BlockRule) (p : ReadRule α) (r : Rule) := Yields g body p (AngleSyntax g r)

structure Children (g : Rules) (body : BlockRule) (child : ExprRule) : Prop where
  chain : ∀ k, 0 < k → Yields g body (child k) (Chain g k)

theorem Children.full (read : Children g body child) (forms : Grammar.Angles.Supplies g shapes) :
    Produces g body (child 1) value := by
  intro s x t scope h
  obtain ⟨span,tree⟩ := read.chain 1 (by decide) scope h
  exact ⟨span,tree.syntax forms⟩

end Shapes
end Logical
end ViveProofs.Parser
