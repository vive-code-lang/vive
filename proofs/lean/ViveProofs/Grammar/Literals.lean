-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

/-! S-LEX-001 and S-FRAME-001 define classes over complete token
spellings. The grammar admits decimal floats and escaped Unicode strings.
The value lexer currently splits decimal points from adjoining digits, and
the mixed lexer retains quoted spellings for a later reader. Membership
here is a fact about syntax, independent of those profiles' admission. -/

namespace ViveProofs.Grammar.Lexical

private def digitTail : List Char → List Char
  | '_' :: d :: ds => if d.isDigit then digitTail ds else '_' :: d :: ds
  | d :: ds => if d.isDigit then digitTail ds else d :: ds
  | [] => []

/-- Decimal digit runs allow a separator between successive digits,
    including in the fraction and exponent. -/
private def digits : List Char → Option (List Char)
  | [] => none
  | d :: ds => if d.isDigit then some (digitTail ds) else none

private def exponent : List Char → Bool
  | 'e' :: cs | 'E' :: cs =>
    let rest := match cs with
      | '+' :: ds | '-' :: ds => ds
      | _ => cs
    digits rest == some []
  | _ => false

/-- A fractional part and/or exponent follows a nonempty integer part. -/
def floating (text : String) : Bool :=
  match digits text.toList with
  | some ('.' :: rest) =>
    match digits rest with
    | some cs => cs.isEmpty || exponent cs
    | none => false
  | some cs => exponent cs
  | none => false

private def hex (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private inductive Mode where
  | text
  | code (value : Option Nat)

private def stringBody : Mode → List Char → Bool
  | .text, ['"'] => true
  | .text, '\\' :: 'u' :: '{' :: rest => stringBody (.code none) rest
  | .text, '\\' :: c :: rest =>
      ['\\', '"', 'n', 'r', 't', '0'].contains c && stringBody .text rest
  | .text, c :: rest => c != '"' && c != '\n' && c != '\\' && stringBody .text rest
  | .code (some n), '}' :: rest => decide n.isValidChar && stringBody .text rest
  | .code n, c :: rest =>
      match hex c with
      | some d => stringBody (.code (some (n.getD 0 * 16 + d))) rest
      | none => false
  | _, [] => false

/-- Surface strings use Unicode scalar escapes. Each raw Lean character
already carries a proof that it is a scalar. -/
def stringLiteral (text : String) : Bool :=
  match text.toList with
  | '"' :: rest => stringBody .text rest
  | _ => false

/-- The natural value of a sequence of hexadecimal digits in source order. -/
def hexCode : List Char → Nat → Option Nat
  | [], n => some n
  | c :: cs, n => (hex c).bind fun d => hexCode cs (n * 16 + d)

private theorem codeBody (s : List Char) (h : hexCode s m = some n) :
    stringBody (.code (some m)) (s ++ ['}', '"']) = decide n.isValidChar := by
  induction s generalizing m with
  | nil => cases Option.some.inj h; simp [stringBody]
  | cons c cs ih =>
    cases digit : hex c with
    | none => simp [hexCode, digit] at h
    | some d =>
      have ne : c ≠ '}' := by
        intro e
        subst c
        have : hex '}' = none := by decide
        rw [this] at digit
        contradiction
      simp only [hexCode, digit, Option.bind_some] at h
      simpa [stringBody, ne, digit] using ih h

/-- A Unicode escape containing only hex digits forms a string exactly
when it is nonempty and denotes a scalar outside the surrogate interval. -/
theorem unicode_escape (s : List Char) (h : hexCode s 0 = some n) :
    stringLiteral (String.mk (['"', '\\', 'u', '{'] ++ s ++ ['}', '"'])) = true ↔
      s ≠ [] ∧ n.isValidChar := by
  cases s with
  | nil => simp [stringLiteral, stringBody, hex]
  | cons c cs =>
    cases digit : hex c with
    | none => simp [hexCode, digit] at h
    | some d =>
      simp [hexCode, digit] at h
      simp [stringLiteral, stringBody, digit, codeBody cs h]

private def quotedSymbol : List Char → Bool
  | ['`'] => true
  | '\\' :: c :: rest => c != '\n' && quotedSymbol rest
  | c :: rest => c != '`' && c != '\n' && quotedSymbol rest
  | [] => false

/-- Core names permit hyphens. Backticks delimit one physical symbol
even when it contains punctuation. -/
def physicalName (text : String) : Bool :=
  match text.toList with
  | '`' :: rest => quotedSymbol rest
  | _ => Vive.Identifier.valid text true

end ViveProofs.Grammar.Lexical
