-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Lines

/-!
# C-LEX-001 · Core lexical grammar

A word consists of a maximal contiguous sequence of bytes. Its mode
tracks nesting in angle brackets and, after a colon, in dimensions.
Quoted arguments and their escapes protect the enclosed bytes. The
mode is reset between words. A comment starts at an unquoted hash,
including inside nested type arguments. Incomplete type arguments and
quoted strings can still form words. Their consumers check their syntax.
-/

namespace ViveProofs.CoreSyntax

def Space (b : UInt8) : Prop := b = 32 ∨ b = 9 ∨ b = 13 ∨ b = 10
instance (b : UInt8) : Decidable (Space b) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

inductive Quote where
  | outside | quoted | escaped
  deriving DecidableEq, Repr

structure Mode where
  depth : Nat := 0
  quote : Quote := .outside
  dimensions : Bool := false
  deriving DecidableEq, Repr

def Mode.ends (m : Mode) (b : UInt8) : Prop :=
  m.quote = .outside ∧ (b = 35 ∨ (m.depth = 0 ∧ (Space b ∨ b = 40 ∨ b = 41)))

instance (m : Mode) (b : UInt8) : Decidable (m.ends b) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ (_ ∧ (_ ∨ _ ∨ _)))))

def Mode.consume (m : Mode) (b : UInt8) : Mode :=
  match m.quote with
  | .escaped => {m with quote := .quoted}
  | .quoted =>
    if b = 34 then {m with quote := .outside}
    else if b = 92 then {m with quote := .escaped}
    else m
  | .outside =>
    if b = 34 then {m with quote := .quoted}
    else if b = 58 then {m with dimensions := true}
    else if b = 60 ∨ (m.dimensions ∧ b = 91) then {m with depth := m.depth + 1}
    else if b = 62 ∨ (m.dimensions ∧ b = 93) then {m with depth := m.depth - 1}
    else m

/-- The bytes in the half-open interval belong to a word starting in mode m. -/
inductive Read (s : String) : Nat → Mode → Nat → Mode → Prop where
  | here : Read s i m i m
  | step (at_ : i < s.utf8ByteSize) (accepts : ¬m.ends (byte s i))
      (rest : Read s (i+1) (m.consume (byte s i)) j n) : Read s i m j n

theorem Read.ordered (h : Read s i m j n) : i ≤ j := by
  induction h <;> omega

/-- End of a maximal word. EOF or the next separator witnesses maximality. -/
def Maximal (s : String) (stop i : Nat) (m : Mode) (j : Nat) : Prop :=
  ∃ n, Read s i m j n ∧ (j = stop ∨ (j < stop ∧ n.ends (byte s j)))

theorem Maximal.ordered (h : Maximal s stop i m j) : i ≤ j ∧ j ≤ stop := by
  obtain ⟨_,read,last⟩ := h
  exact ⟨read.ordered, by rcases last with rfl | ⟨_,_⟩ <;> omega⟩

/-- The production reader emits literal parenthesis tokens. All other
    tokens are original substrings, including quotes and escape spelling. -/
inductive Token where
  | openParen (at_ : Nat)
  | closeParen (at_ : Nat)
  | word (start stop : Nat)
  deriving DecidableEq, Repr

def Token.first : Token → Nat
  | .openParen i | .closeParen i | .word i _ => i

def Token.stop : Token → Nat
  | .openParen i | .closeParen i => i + 1
  | .word _ j => j

def Token.text (s : String) : Token → String
  | .openParen _ => "("
  | .closeParen _ => ")"
  | .word i j => s.extract ⟨i⟩ ⟨j⟩

/-- Core tokens in [i, stop), in source order. Spaces and a comment
    suffix are omitted. Parentheses delimit exactly one byte at depth 0. -/
inductive Tokens (s : String) (stop : Nat) : Nat → List Token → Prop where
  | eof : Tokens s stop stop []
  | comment (inside : i < stop) (hash : byte s i = 35) : Tokens s stop i []
  | gap (inside : i < stop) (space : Space (byte s i))
      (rest : Tokens s stop (i+1) tail) : Tokens s stop i tail
  | openParen (inside : i < stop) (left : byte s i = 40)
      (rest : Tokens s stop (i+1) tail) : Tokens s stop i (.openParen i :: tail)
  | closeParen (inside : i < stop) (right : byte s i = 41)
      (rest : Tokens s stop (i+1) tail) : Tokens s stop i (.closeParen i :: tail)
  | word (extent : Maximal s stop i {} j) (positive : i < j)
      (rest : Tokens s stop j tail) : Tokens s stop i (.word i j :: tail)

end ViveProofs.CoreSyntax
