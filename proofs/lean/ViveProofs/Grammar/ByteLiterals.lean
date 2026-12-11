-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import ViveProofs.Grammar.ByteLiterals.Spelling
import ViveProofs.Grammar.Lexer.Locations

/-! The exact contents of a physical byte literal. Its interpreted
    byte count includes zeroes and multibyte Unicode scalars. Bytes
    introduced by hexadecimal escapes can have any value. -/
namespace ViveProofs.Grammar.ByteLiterals
open Vive.Core.ByteLiterals

private theorem lowercase (c : Char) :
    c.toLower.toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
  unfold Char.toLower
  dsimp only
  split
  · rename_i upper
    have valid : (c.toNat+32).isValidChar := .inl (by omega)
    rw [Char.ofNat, dif_pos valid]
    rfl
  · rfl

theorem hex_iff : hex c = some n ↔ Nibble c n := by
  unfold hex
  simp only [Bool.and_eq_true, decide_eq_true_eq, pure]
  change (if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
    else if 97 ≤ c.toLower.toNat ∧ c.toLower.toNat ≤ 102 then some (10 + c.toLower.toNat - 97)
    else none) = some n ↔ _
  rw [lowercase]
  unfold Nibble
  split <;> (repeat' split) <;> simp only [Option.some.injEq, reduceCtorEq, false_iff] <;> omega

theorem short_iff : shortEscape c = some b ↔ Short c b := by
  unfold shortEscape Short
  split <;> simp_all [eq_comm]

private theorem append_scalar (bytes : Array UInt8) (c : Char) :
    (if c.toNat < 128 then bytes.push c.toNat.toUInt8 else (String.singleton c).toUTF8.data.foldl Array.push bytes)
      = bytes ++ (String.utf8EncodeChar c).toArray := by
  split
  · rename_i small
    have narrow : c.val ≤ 127 := by change c.toNat ≤ 127; omega
    rw [String.utf8EncodeChar, if_pos narrow, Array.push_eq_append_singleton]
    rfl
  · rw [←Array.foldl_toList, List.foldl_push]
    simp [String.singleton, String.toUTF8]

private theorem append_byte (out : Array UInt8) (b : UInt8) (rest : List UInt8) :
    out.push b ++ rest.toArray = out ++ (b :: rest).toArray := by
  rw [List.toArray_cons, ←Array.append_assoc, Array.append_singleton]

private theorem Body.run {raw : List Char} (h : Body raw payload) (out : Array UInt8) :
    decode.read raw out = .ok (out ++ payload.toArray) := by
  induction h generalizing out with
  | endMark => rw [decode.read.eq_1]; simp [pure, Except.pure]
  | raw mark ordinary _ ih =>
    rw [decode.read.eq_5 _ _ _ (by intros; contradiction) mark
      (by intros; contradiction) (by intros; contradiction), append_scalar, ih]
    simp [Array.append_assoc]
  | escaped h _ ih =>
    have no := h.not_hex
    rw [decode.read.eq_4 _ _ _ (by intros; contradiction), short_iff.mpr h]
    dsimp only
    rw [ih, append_byte]
  | hex hi lo _ ih =>
    rw [decode.read.eq_3, hex_iff.mpr hi, hex_iff.mpr lo]
    dsimp only
    rw [ih, append_byte]
    rfl

private theorem none_of (h : ∀ a, x = some a → False) : x = none := by
  cases x with
  | none => rfl
  | some a => exact (h a rfl).elim

private theorem of_read (seen : decode.read raw acc = .ok out) : ∃ bytes, Body raw bytes := by
  fun_induction decode.read raw acc with
  | case1 => exact ⟨_, .endMark⟩
  | case2 tail acc no => rw [decode.read.eq_2 _ _ no] at seen; contradiction
  | case3 a b rest bytes hi high lo low ih =>
    rw [decode.read.eq_3, high, low] at seen
    obtain ⟨_, tail⟩ := ih seen
    exact ⟨_, .hex (hex_iff.mp high) (hex_iff.mp low) tail⟩
  | case4 a b rest bytes hi high no =>
    rw [decode.read.eq_3, high, none_of no] at seen
    contradiction
  | case5 a b rest bytes no =>
    rw [decode.read.eq_3, none_of no] at seen
    contradiction
  | case6 c rest bytes notHex b short ih =>
    rw [decode.read.eq_4 _ _ _ notHex, short] at seen
    obtain ⟨_, tail⟩ := ih seen
    exact ⟨_, .escaped (short_iff.mp short) tail⟩
  | case7 c rest bytes notHex no =>
    rw [decode.read.eq_4 _ _ _ notHex, none_of no] at seen
    contradiction
  | case8 c rest bytes notEnd notMark notHex notEsc _ ih =>
    rw [decode.read.eq_5 _ _ _ notEnd notMark notHex notEsc] at seen
    obtain ⟨_, tail⟩ := ih seen
    have notSlash : c ≠ '\\' := by
      intro eq
      cases rest with
      | nil => cases tail
      | cons _ _ => exact notEsc _ _ eq rfl
    exact ⟨_, .raw notMark notSlash tail⟩
  | case9 => rw [decode.read.eq_6] at seen; contradiction

/-- Production decoding computes exactly the bytes described by the
    scalar and escape rules, with no added terminator. -/
theorem decode_iff : decode text = .ok bytes ↔ Literal text bytes.toList := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · rename_i raw eq
      obtain ⟨payload, valid⟩ := of_read h
      rw [valid.run] at h
      cases Except.ok.inj h
      exact ⟨raw, eq, by simpa using valid⟩
    · contradiction
  · rintro ⟨raw, eq, valid⟩
    unfold decode
    rw [eq]
    simp [valid.run]

open Vive.Surface (lexMixed Site)

/-- The physical operand is one located token, including when the next
    token starts immediately after its closing quote. The following
    column counts source scalars, independently of decoded byte count. -/
theorem Token.scan (t : Token text payload) :
    Lexer.Scan true path (.atPosition line col) (text.toList ++ rest) result ↔
      ∃ after, Lexer.Scan true path (.atPosition line (col + text.length)) rest after ∧
        result = after.map ((Site.atPosition line col).token text :: ·) := by
  obtain ⟨xs, eq, body⟩ := t.2
  have noLF := t.1
  rw [eq] at noLF
  have quote := body.quoted (List.forall_mem_cons.mp noLF).2
  rw [eq, Lexer.Scan.quoted_iff (by decide) quote, ←eq, Lexer.advance_same line col t.1]
  rfl

/-- Exact scanner and decoder results for the complete source of a
    physical byte literal. -/
theorem source_iff :
    Token text data.toList ↔
      lexMixed path text line = .ok #[(Site.atPosition line 1).token text,
        (Site.atPosition line (1 + text.length)).token "<eof>"] ∧ decode text = .ok data := by
  constructor
  · intro h
    refine ⟨Lexer.lexMixed_ok_iff.mpr ?_, decode_iff.mpr h.2⟩
    rw [←List.append_nil text.toList, h.scan]
    exact ⟨_, .eof, rfl⟩
  · rintro ⟨found, value⟩
    have body := (Lexer.lexMixed_located found).tokens.2
    exact ⟨(body ((Site.atPosition line 1).token text) (by simp)).2.form.line, decode_iff.mp value⟩

/-- The EBNF class for a physical byte operand. -/
def byteString (text : String) := !(text.toList.contains '\n') && (decode text).isOk

theorem byteString_iff : byteString text ↔ ∃ payload, Token text payload := by
  have line : (!text.toList.contains '\n') ↔ Lexer.SingleLine text.toList := by
    simp [Lexer.SingleLine, Lexer.Run]
    exact ⟨fun no c m eq => no (eq ▸ m), fun all mem => all _ mem rfl⟩
  rw [byteString, Bool.and_eq_true, line]
  constructor
  · rintro ⟨noLF, ok⟩
    cases hit : decode text with
    | ok b => exact ⟨_, noLF, decode_iff.mp hit⟩
    | error _ => rw [hit] at ok; contradiction
  · rintro ⟨bs, noLF, valid⟩
    refine ⟨noLF, ?_⟩
    rw [(decode_iff (bytes := bs.toArray)).mpr valid]
    rfl

end ViveProofs.Grammar.ByteLiterals
