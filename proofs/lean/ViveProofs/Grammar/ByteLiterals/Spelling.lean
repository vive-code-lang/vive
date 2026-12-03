-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Quotes

/-! Byte operands in physical procedures. An ordinary scalar emits its
    UTF-8 encoding. The short escapes emit one named byte. Two hex
    digits after \x emit a byte with that value. Embedded zeroes count
    toward the payload length, which excludes the enclosing quotes. -/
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

inductive Body : List Char → List UInt8 → Prop
  | endMark : Body ['"'] []
  | raw (mark : c ≠ '"') (plain : c ≠ '\\') (tail : Body cs bytes) :
      Body (c :: cs) (String.utf8EncodeChar c ++ bytes)
  | escaped (short : Short c b) (tail : Body cs bytes) : Body ('\\' :: c :: cs) (b :: bytes)
  | hex (high : Nibble a hi) (low : Nibble b lo) (tail : Body cs bytes) :
      Body ('\\' :: 'x' :: a :: b :: cs) (octet hi lo :: bytes)

def Literal (text : String) (bytes : List UInt8) :=
  ∃ body, text.toList = '"' :: body ∧ Body body bytes

/-- Physical input tokens end on the same line that opened the quote. -/
def Token (text : String) (bytes : List UInt8) := Lexer.SingleLine text.toList ∧ Literal text bytes

private theorem Nibble.ordinary (h : Nibble c n) : c ≠ '"' ∧ c ≠ '\\' := by
  unfold Nibble at h
  constructor <;> rintro rfl <;> simp at h

theorem Body.quoted (h : Body cs bytes) (line : Lexer.SingleLine cs) : Lexer.ThroughQuote '"' cs := by
  induction h with
  | endMark => exact .close
  | raw mark ordinary _ ih =>
    obtain ⟨first, after⟩ := List.forall_mem_cons.mp line
    exact .plain first mark ordinary (ih after)
  | escaped _ _ ih =>
    obtain ⟨c, tail⟩ := List.forall_mem_cons.mp (List.forall_mem_cons.mp line).2
    exact .slash (.escaped c (ih tail))
  | hex hi lo _ ih =>
    obtain ⟨x, rest⟩ := List.forall_mem_cons.mp (List.forall_mem_cons.mp line).2
    obtain ⟨a, rest⟩ := List.forall_mem_cons.mp rest
    obtain ⟨b, tail⟩ := List.forall_mem_cons.mp rest
    exact .slash (.escaped x (.plain a hi.ordinary.1 hi.ordinary.2 (.plain b lo.ordinary.1 lo.ordinary.2 (ih tail))))

end ViveProofs.Grammar.ByteLiterals
