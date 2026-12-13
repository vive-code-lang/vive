-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.IntegerOp
import ViveProofs.Parser.Cursor
import ViveProofs.Grammar.Lexer.Locations

/-! S-EXPR-001. These are the binary operators of the production value
    profile. The range marker at precedence five delimits counts and
    windows. The value parser handles it in those separate forms. -/

namespace ViveProofs.Parser
open Vive.Surface
open Vive.Surface.Parser (power)
open ViveProofs.Grammar.Lexer

def precedences : List (String × Nat) :=
  [("||",1), ("&&",2), ("==",4), ("!=",4), ("<",4), ("<=",4), (">",4), (">=",4),
   ("|",6), ("^",7), ("&",8), ("<<",9), (">>",9), ("<<%",9), (">>%",9),
   ("+",10), ("-",10), ("+%",10), ("-%",10), ("*",11), ("/",11), ("%",11), ("*%",11)]

def priority (w : String) : Nat :=
  ((precedences.find? (·.1 == w)).map Prod.snd).getD 0

theorem priority_mem (h : 0 < priority name) : (name, priority name) ∈ precedences := by
  cases eq : precedences.find? (·.1 == name) with
  | none => simp [priority, eq] at h
  | some pair =>
    obtain ⟨spelling, n⟩ := pair
    have same := List.find?_some eq
    cases beq_iff_eq.mp same
    simpa only [priority, eq, Option.map_some, Option.getD_some] using List.mem_of_find?_eq_some eq

theorem numeric_iff : (IntegerOp.parse? word).isSome ↔ 5 ≤ priority word := by
  constructor
  · intro hit
    unfold IntegerOp.parse? at hit
    split at hit <;> try decide +kernel
    unfold IntegerOp.shift? at hit
    split at hit <;> first | decide +kernel | contradiction
  · intro h
    have all : ∀ row ∈ precedences, 5 ≤ row.2 → (IntegerOp.parse? row.1).isSome := by decide +kernel
    exact all _ (priority_mem (by omega)) h

theorem priority_iff (h : 0 < p) : priority name = p ↔ (name,p) ∈ precedences := by
  constructor
  · rintro rfl
    exact priority_mem h
  · have exact_ : ∀ row ∈ precedences, priority row.1 = row.2 := by decide +kernel
    exact exact_ (name,p)

private def initials : List Char := ['|','&','=','!','<','>','^','+','-','*','/','%']

private theorem starts : ∀ p ∈ precedences, p.1.front ∈ initials := by decide +kernel

private theorem priority_initial (outside : w.front ∉ initials) : power w = priority w := by
  have left : w ≠ "<<%" := by rintro rfl; exact outside (by decide)
  have right : w ≠ ">>%" := by rintro rfl; exact outside (by decide)
  have none_ : precedences.find? (·.1 == w) = none := by
    apply List.find?_eq_none.mpr
    intro p m eq
    have eq := beq_iff_eq.mp eq
    apply outside
    rw [← eq]
    exact starts p m
  simp only [priority, none_, Option.map_none, Option.getD_none, power,
    beq_iff_eq, Bool.or_eq_true, left, right, or_self, ↓reduceIte]
  split
  · rfl
  · split <;> simp_all [initials]

local instance (c : Char) : Decidable (Grammar.Lexical.Initial c) := by
  unfold Grammar.Lexical.Initial
  infer_instance

private theorem different : ∀ c ∈ initials, ¬Grammar.Lexical.Initial c ∧ ¬Digit false c ∧ ¬Quote c := by
  decide +kernel

private theorem on_punctuation (h : Punctuation mode xs) :
    power (String.mk xs) = priority (String.mk xs) := by
  cases h with
  | one inside =>
    have h₁ : ∀ c ∈ singles, power (String.mk [c]) = priority (String.mk [c]) := by decide +kernel
    rcases inside with base | ⟨_, rfl⟩
    · exact h₁ _ base
    · decide
  | two inside =>
    have h₂ : ∀ p ∈ doubles, power (String.mk [p.1,p.2]) = priority (String.mk [p.1,p.2]) := by decide +kernel
    exact h₂ _ inside
  | three inside => rcases inside with rfl | rfl <;> decide
  | inclusive => decide

/-- The fast production dispatch and the explicit precedence table agree
    on every lexeme in either profile. -/
theorem lexeme_priority (h : Lexeme mode xs) : power (String.mk xs) = priority (String.mk xs) := by
  cases xs with
  | nil => exact (Lexeme.not_nil h).elim
  | cons c cs =>
    cases h with
    | name n => exact priority_initial (fun bad => (different c bad).1 n.1)
    | number n => exact priority_initial (fun bad => (different c bad).2.1 n.first)
    | punctuation p => exact on_punctuation p
    | binary _ => exact priority_initial (by decide : 'b' ∉ initials)
    | quoted _ mark _ => exact priority_initial (fun bad => (different c bad).2.2 mark)

/-- All token positions of an array, with the same end-marker lookahead
    convention as the cursor. -/
def Ranked (tokens : Array Token) : Prop :=
  ∀ t ∈ tokens.toList, power t.text = priority t.text

theorem lex_ranked (lexed : lex path text line = .ok ts) : Ranked ts := by
  intro tok h
  rcases lex_member lexed h with end_ | lexeme
  · rw [end_]; decide
  · exact lexeme_priority lexeme

theorem lexMixed_ranked (lexed : lexMixed path text line = .ok ts) : Ranked ts := by
  intro tok h
  rcases lexMixed_member lexed h with end_ | lexeme
  · rw [end_]; decide
  · exact lexeme_priority lexeme

theorem Ranked.at (h : Ranked s.tokens) : power (token s i).text = priority (token s i).text := by
  unfold token
  cases hit : s.tokens[s.pos+i]? with
  | some t => exact h _ (Array.mem_toList.mpr (Array.mem_of_getElem? hit))
  | none =>
    rw [Array.back!_eq_back?]
    cases last : s.tokens.back? with
    | none => decide
    | some t => exact h _ (Array.mem_toList.mpr (Array.mem_of_getElem? last))

def Infix.comparison (p : Nat) : Bool := p == 4

end ViveProofs.Parser
