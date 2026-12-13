-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Quotes
import Vive.Core.ByteLiterals.Hex

/-! Byte operands in physical procedures. An ordinary scalar emits its
    UTF-8 encoding. The short escapes emit one named byte. Two hex
    digits after \x emit a byte with that value. Embedded zeroes count
    toward the payload length, which excludes the enclosing quotes. -/
namespace ViveProofs.Grammar.Lexical
open Vive.Core.ByteLiterals (hex)

/-- The natural value of a sequence of hexadecimal digits in source order. -/
def hexCode : List Char → Nat → Option Nat
  | [], n => some n
  | c :: cs, n => (hex c).bind fun d => hexCode cs (n * 16 + d)

private theorem hex_other (h : hex c = some d) (unknown : hex a = none) : c ≠ a := by
  rintro rfl
  rw [unknown] at h
  contradiction

theorem code_quoted (val : hexCode ds start = some n) (tail : Lexer.ThroughQuote '"' rest) :
    Lexer.ThroughQuote '"' (ds ++ rest) := by
  induction ds generalizing start with
  | nil => exact tail
  | cons c ds ih =>
    obtain ⟨_,digit,more⟩ := Option.bind_eq_some.mp val
    exact .plain (hex_other digit (by decide)) (hex_other digit (by decide)) (hex_other digit (by decide)) (ih more)

end ViveProofs.Grammar.Lexical

namespace ViveProofs.Grammar.ByteLiterals

def Nibble (c : Char) (n : Nat) :=
  (48 ≤ c.toNat ∧ c.toNat ≤ 57 ∧ n = c.toNat - 48) ∨
  (65 ≤ c.toNat ∧ c.toNat ≤ 70 ∧ n = c.toNat - 65 + 10) ∨
  (97 ≤ c.toNat ∧ c.toNat ≤ 102 ∧ n = c.toNat - 97 + 10)

theorem Nibble.bound (h : Nibble c n) : n < 16 := by unfold Nibble at h; omega

def octet (high low : Nat) : UInt8 := (16 * high + low).toUInt8

theorem Nibble.value (h : Nibble a hi) (l : Nibble b lo) :
    (octet hi lo).toNat = 16 * hi + lo := by
  have := h.bound
  have := l.bound
  rw [octet, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

def Short (c : Char) (byte : UInt8) :=
  (c,byte) ∈ [('"',34), ('\\',92), ('n',10), ('r',13), ('t',9), ('0',0)]

theorem Short.not_hex (h : Short c b) : c ≠ 'x' := by
  rintro rfl
  simp [Short] at h

theorem Short.not_unicode (h : Short c b) : c ≠ 'u' := by
  rintro rfl
  simp [Short] at h

inductive Body : Bool → List Char → List UInt8 → Prop
  | endMark : Body octets ['"'] []
  | raw (mark : c ≠ '"') (plain : c ≠ '\\') (line : c ≠ '\n') (tail : Body octets cs bytes) :
      Body octets (c :: cs) (String.utf8EncodeChar c ++ bytes)
  | escaped (short : Short c b) (tail : Body octets cs bytes) : Body octets ('\\' :: c :: cs) (b :: bytes)
  | hex (high : Nibble a hi) (low : Nibble b lo) (tail : Body true cs bytes) :
      Body true ('\\' :: 'x' :: a :: b :: cs) (octet hi lo :: bytes)
  | unicode (live : ds ≠ []) (value : Lexical.hexCode ds 0 = some n) (scalar : n.isValidChar)
      (tail : Body false cs bytes) :
      Body false ('\\' :: 'u' :: '{' :: (ds ++ '}' :: cs)) (String.utf8EncodeChar (Char.ofNat n) ++ bytes)

inductive Literal (text : String) (bytes : List UInt8) : Prop
  | text (mark : text.toList = '"' :: cs) (body : Body false cs bytes)
  | binary (mark : text.toList = 'b' :: '"' :: cs) (body : Body true cs bytes)

/-- Physical input tokens end on the same line that opened the quote. -/
def Token (text : String) (bytes : List UInt8) := Lexer.SingleLine text.toList ∧ Literal text bytes

private theorem Nibble.ordinary (h : Nibble c n) : c ≠ '\n' ∧ c ≠ '"' ∧ c ≠ '\\' := by
  unfold Nibble at h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h

theorem Body.quoted (h : Body octets cs bytes) : Lexer.ThroughQuote '"' cs := by
  induction h with
  | endMark => exact .close
  | raw mark plain line _ ih => exact .plain line mark plain ih
  | escaped esc _ ih =>
    apply Lexer.QuoteTail.slash (.escaped ?_ ih)
    rintro rfl
    simp [Short] at esc
  | hex hi lo _ ih =>
    exact .slash (.escaped (by decide) (.plain hi.ordinary.1 hi.ordinary.2.1 hi.ordinary.2.2
      (.plain lo.ordinary.1 lo.ordinary.2.1 lo.ordinary.2.2 ih)))
  | unicode _ value _ _ ih =>
    have inside := Lexical.code_quoted value (rest := '}' :: _) (.plain (by decide) (by decide) (by decide) ih)
    exact .slash (.escaped (by decide) (.plain (by decide) (by decide) (by decide) inside))

end ViveProofs.Grammar.ByteLiterals
