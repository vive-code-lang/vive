-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Decimal.Digits
import ViveProofs.Grammar.Literals.Floating

/-!
# Assigning an exact decimal value to a lexical spelling

Digit runs use the lexer's declarative grammar, including optional
separators. The coefficient is the integer and fractional digits
concatenated in order. The decimal shift is the signed exponent
minus the number of fractional digits. `Literal` relates the
original characters to these two mathematical quantities. It
covers an integer part followed by an optional point and exponent,
and connects to every recognized floating token.
-/

namespace ViveProofs.Arithmetic.Floating.Decimal

open Grammar.Lexer (DigitTail)
open Grammar.Lexical (SignedDigits FloatTail)

abbrev Run := Grammar.Lexer.Digits false

def erase (ds : List Char) := ds.filter (· != '_')

inductive Sign where
  | plain
  | plus
  | minus
  deriving Repr, DecidableEq

def Sign.label : Sign → List Char
  | .plain => []
  | .plus => ['+']
  | .minus => ['-']

def Sign.power (sign : Sign) (n : Nat) := if sign = .minus then -(n : Int) else (n : Int)

inductive Exponent : List Char → Int → Prop where
  | absent : Exponent [] 0
  | write (marker : c = 'e' ∨ c = 'E') (sign : Sign) (digits : Run ds) :
      Exponent (c :: (sign.label ++ ds)) (sign.power (number (erase ds)))

inductive Literal : List Char → Nat → Int → Prop where
  | whole (whole : Run ds) (power : Exponent more e) : Literal (ds ++ more) (number (erase ds)) e
  | point (whole : Run ds) (fraction : Run fs) (power : Exponent more e) :
      Literal (ds ++ '.' :: (fs ++ more)) (number (erase ds ++ erase fs)) (e - (erase fs).length)

theorem exponent_read (h : Grammar.Lexical.Exponent xs) : ∃ n, Exponent xs n := by
  obtain ⟨c,ds,rfl,marker,info⟩ := h
  cases info with
  | plain digits => exact ⟨_, .write marker .plain digits⟩
  | signed sign digits =>
    rcases sign with rfl|rfl
    · exact ⟨_, .write marker .plus digits⟩
    · exact ⟨_, .write marker .minus digits⟩

theorem lexical_read (h : Grammar.Lexical.Floating text) : ∃ n e, Literal text.toList n e := by
  obtain ⟨ds, rest, split, valid, tail⟩ := h
  rw [split]
  cases tail with
  | power h =>
    obtain ⟨e, parsed⟩ := exponent_read h
    exact ⟨_, _, .whole valid parsed⟩
  | point digits end_ =>
    rcases end_ with rfl|field
    · exact ⟨_, _, .point valid digits .absent⟩
    · obtain ⟨e, parsed⟩ := exponent_read field
      exact ⟨_, _, .point valid digits parsed⟩

end ViveProofs.Arithmetic.Floating.Decimal
