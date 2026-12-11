-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import ViveProofs.Text.Cursor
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
    (if c.toNat < 128 then bytes.push c.toNat.toUInt8 else (String.utf8EncodeChar c).foldl Array.push bytes)
      = bytes ++ (String.utf8EncodeChar c).toArray := by
  split
  · rename_i small
    have narrow : c.val ≤ 127 := by change c.toNat ≤ 127; omega
    rw [String.utf8EncodeChar, if_pos narrow, Array.push_eq_append_singleton]
    rfl
  · exact List.foldl_push ..

private theorem append_byte (out : Array UInt8) (b : UInt8) (rest : List UInt8) :
    out.push b ++ rest.toArray = out ++ (b :: rest).toArray := by
  rw [List.toArray_cons, ←Array.append_assoc, Array.append_singleton]

private theorem exhausted {i : String.Pos} (h : Text.Suffix s i.byteIdx []) :
    s.atEnd i = true := by simp [String.atEnd,h.empty]

private theorem current {i : String.Pos} (h : Text.Suffix s i.byteIdx (c :: cs)) :
    s.atEnd i = false ∧ s.get i = c := by
  exact ⟨by simpa [String.atEnd] using h.inside,h.char⟩

private theorem Body.run {raw : List Char} {i : String.Pos} (h : Body raw payload) (at_ : Text.Suffix s i.byteIdx raw)
    (out : Array UInt8) : decode.read s i out = .ok (out ++ payload.toArray) := by
  induction h generalizing i out with
  | endMark =>
    rw [decode.read.eq_1]
    simp [current at_,exhausted at_.next_tail,pure,Except.pure]
  | raw mark ordinary _ ih =>
    rw [decode.read.eq_1]
    simp [-List.foldl_push,current at_,mark,ordinary,append_scalar,ih at_.next_tail,Array.append_assoc]
  | escaped h _ ih =>
    rw [decode.read.eq_1]
    simp [current at_,current at_.next_tail,h.not_hex,short_iff.mpr h,
      ih at_.next_tail.next_tail,append_byte]
  | hex hi lo _ ih =>
    rw [decode.read.eq_1]
    have high := at_.next_tail.next_tail
    have low := high.next_tail
    simp [current at_,current at_.next_tail,current high,current low,hex_iff.mpr hi,hex_iff.mpr lo,
      ih low.next_tail,append_byte,octet]

private theorem of_read {i : String.Pos} (at_ : Text.Suffix s i.byteIdx raw)
    (seen : decode.read s i acc = .ok out) : ∃ bytes, Body raw bytes := by
  rw [decode.read.eq_1] at seen
  cases raw with
  | nil => simp [exhausted at_] at seen
  | cons c rest =>
    have restAt := at_.next_tail
    if mark : c = '"' then
      subst c
      cases rest with
      | nil => exact ⟨_,.endMark⟩
      | cons _ _ => simp [current at_,current restAt] at seen
    else if slash : c = '\\' then
      subst c
      cases rest with
      | nil => simp [current at_,exhausted restAt] at seen
      | cons c rest =>
        have tailAt := restAt.next_tail
        if long : c = 'x' then
          subst c
          cases rest with
          | nil => simp [current at_,current restAt,exhausted tailAt] at seen
          | cons a rest =>
            have lowAt := tailAt.next_tail
            cases rest with
            | nil => simp [current at_,current restAt,current tailAt,exhausted lowAt] at seen
            | cons b rest =>
              simp [current at_,current restAt,current tailAt,current lowAt] at seen
              split at seen <;> try contradiction
              rename_i hi lo high low
              obtain ⟨_,tail⟩ := of_read lowAt.next_tail seen
              exact ⟨_,.hex (hex_iff.mp high) (hex_iff.mp low) tail⟩
        else
          simp [current at_,current restAt,long] at seen
          split at seen <;> try contradiction
          rename_i b short
          obtain ⟨_,tail⟩ := of_read tailAt seen
          exact ⟨_,.escaped (short_iff.mp short) tail⟩
    else
      simp [current at_,mark,slash] at seen
      obtain ⟨_,tail⟩ := of_read restAt seen
      exact ⟨_,.raw mark slash tail⟩
termination_by raw.length

/-- Production decoding computes exactly the bytes described by the
    scalar and escape rules, with no added terminator. -/
theorem decode_iff : decode text = .ok bytes ↔ Literal text bytes.toList := by
  have start := Text.Suffix.start text
  unfold Literal
  cases source : text.toList with
  | nil =>
    rw [source] at start
    have empty : text.front = default := start.get
    simp [decode,empty]
  | cons c rest =>
    rw [source] at start
    have first : text.front = c := start.char
    if mark : c = '"' then
      rw [mark] at first start ⊢
      have tail : Text.Suffix text 1 rest := start.tail
      simp only [decode,first,beq_self_eq_true,if_pos,List.cons.injEq,true_and,exists_eq_left']
      constructor
      · intro h
        obtain ⟨payload,valid⟩ := of_read tail h
        rw [valid.run tail] at h
        cases Except.ok.inj h
        simpa using valid
      · intro valid
        simp [valid.run tail]
    else simp [decode,first,mark]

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
