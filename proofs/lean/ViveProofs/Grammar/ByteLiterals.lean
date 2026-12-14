-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.ByteLiterals.Unicode
import ViveProofs.Grammar.Lexer.Locations

/-! The exact contents of a physical byte literal. Its interpreted
    byte count includes zeroes and multibyte Unicode scalars. Bytes
    introduced by hexadecimal escapes can have any value. -/
namespace ViveProofs.Grammar.ByteLiterals
open Vive.Core.ByteLiterals

private theorem asciiCaseBit (n : Nat) : n ||| 32 = n / 64 * 64 + 32 + n % 32 := by
  have group := Nat.or_div_two_pow (a := n) (b := 32) (n := 6)
  have bit := Nat.or_mod_two_pow (a := n) (b := 32) (n := 6)
  have letter := Nat.or_mod_two_pow (a := n) (b := 32) (n := 5)
  have high := Nat.right_le_or (n := n % 64) (m := 32)
  simp only [Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.or_zero] at group bit letter
  omega

theorem hex_iff : hex c = some n ↔ Nibble c n := by
  have limit := c.val.toNat_lt
  simp only [hex,Nibble,Char.toNat,UInt32.lt_iff_toNat_lt,UInt32.toNat_sub,
    UInt32.toNat_or,UInt32.toNat_add,UInt32.toNat_ofNat,Nat.reducePow,Nat.reduceMod,
    show '0'.val.toNat = 48 by decide,show 'a'.val.toNat = 97 by decide,asciiCaseBit]
  split <;> (repeat' split) <;> simp only [Option.some.injEq, reduceCtorEq, false_iff] <;> omega

theorem short_iff : shortEscape c = some b ↔ Short c b := by
  unfold shortEscape Short
  split <;> simp_all [eq_comm]

private theorem append_scalar (bytes : Array UInt8) (c : Char) :
    pushScalar bytes c = bytes ++ (String.utf8EncodeChar c).toArray := by
  unfold pushScalar
  split
  · rename_i small
    have narrow : c.val ≤ 127 := by change c.toNat ≤ 127; omega
    rw [String.utf8EncodeChar, if_pos narrow, Array.push_eq_append_singleton]
    rfl
  · exact List.foldl_push ..

private theorem append_byte (out : Array UInt8) (b : UInt8) (rest : List UInt8) :
    out.push b ++ rest.toArray = out ++ (b :: rest).toArray := by
  rw [List.toArray_cons, ←Array.append_assoc, Array.append_singleton]

private theorem Body.run {raw : List Char} {i : String.Pos} (h : Body octets raw payload) (at_ : Text.Suffix s i.byteIdx raw)
    (out : Array UInt8) : decode.read s octets i out = .ok (out ++ payload.toArray) := by
  induction h generalizing i out with
  | endMark =>
    rw [decode.read.eq_1]
    simp [current at_,exhausted at_.next_tail,pure,Except.pure]
  | raw mark ordinary line _ ih =>
    rw [decode.read.eq_1]
    simp [-List.foldl_push,current at_,mark,ordinary,line,append_scalar,ih at_.next_tail,Array.append_assoc]
  | escaped h _ ih =>
    rw [decode.read.eq_1]
    simp [current at_,current at_.next_tail,h.not_hex,h.not_unicode,short_iff.mpr h,
      ih at_.next_tail.next_tail,append_byte]
  | hex hi lo _ ih =>
    rw [decode.read.eq_1]
    have high := at_.next_tail.next_tail
    have low := high.next_tail
    simp [current at_,current at_.next_tail,current high,current low,hex_iff.mpr hi,hex_iff.mpr lo,
      ih low.next_tail,append_byte,octet]

  | unicode live val valid _ ih =>
    obtain ⟨stop, hit, after⟩ := read_unicode at_.next_tail.next_tail live val valid
    rw [decode.read.eq_1]
    simp [current at_,current at_.next_tail,hit,append_scalar,ih after,Array.append_assoc]

private theorem of_read {i : String.Pos} (at_ : Text.Suffix s i.byteIdx raw)
    (seen : decode.read s octets i acc = .ok out) : ∃ bytes, Body octets raw bytes := by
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
          cases octets with
          | false => simp [current at_,current restAt] at seen
          | true =>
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
        else if scalar : c = 'u' then
          subst c
          cases octets with
          | true => simp [current at_,current restAt] at seen
          | false =>
            simp [current at_,current restAt] at seen
            split at seen <;> try contradiction
            rename_i char stop hit
            obtain ⟨ds,rest,n,rfl,live,val,valid,rfl,after⟩ := of_unicode tailAt hit
            obtain ⟨_,tail⟩ := of_read after seen
            exact ⟨_,.unicode live val valid tail⟩
        else
          simp [current at_,current restAt,long,scalar] at seen
          split at seen <;> try contradiction
          rename_i b short
          obtain ⟨_,tail⟩ := of_read tailAt seen
          exact ⟨_,.escaped (short_iff.mp short) tail⟩
    else if line : c = '\n' then
      simp [current at_,line] at seen
    else
      simp [current at_,mark,slash,line] at seen
      obtain ⟨_,tail⟩ := of_read restAt seen
      exact ⟨_,.raw mark slash line tail⟩
termination_by raw.length

theorem text_iff {text : String} : text.front = '"' ↔ ∃ cs, text.toList = '"' :: cs := by
  rcases text with ⟨_ | ⟨c,cs⟩⟩
  · simp; decide
  · have e : (String.mk (c :: cs)).front = c := (Text.Suffix.start _).char
    simp [e]

theorem binary_iff : binary text ↔ ∃ cs, text.toList = 'b' :: '"' :: cs := by
  have start := Text.Suffix.start text
  unfold binary
  cases eq : text.toList with
  | nil =>
    rw [eq] at start
    have empty : text.front = default := start.get
    simp [empty]
  | cons c cs =>
    rw [eq] at start
    have e : text.front = c := start.char
    by_cases mark : c = 'b'
    · cases mark
      have tail : Text.Suffix text 1 cs := start.tail
      cases cs <;> simp [e,tail.get]
    · simp [e,mark]

theorem Literal.quoted {text : String} (h : Literal text bytes) : quoted text := by
  cases h with
  | text eq _ => simp [Vive.Core.ByteLiterals.quoted,text_iff.mpr ⟨_,eq⟩]
  | binary eq _ => simp [Vive.Core.ByteLiterals.quoted,binary_iff.mpr ⟨_,eq⟩]

private theorem read_iff {i : String.Pos} (tail : Text.Suffix text i.byteIdx cs) :
    decode.read text mode i #[] = .ok bytes ↔ Body mode cs bytes.toList := by
  constructor
  · intro h
    obtain ⟨payload,valid⟩ := of_read tail h
    rw [valid.run tail] at h
    cases Except.ok.inj h
    simpa using valid
  · intro valid
    simp [valid.run tail]

/-- Production decoding computes exactly the bytes described by the
    scalar and escape rules, with no added terminator. -/
theorem decode_iff : decode text = .ok bytes ↔ Literal text bytes.toList := by
  have start := Text.Suffix.start text
  constructor
  · intro seen
    unfold decode at seen
    split at seen
    · rename_i mark
      obtain ⟨_,eq⟩ := text_iff.mp (beq_iff_eq.mp mark)
      rw [eq] at start
      exact .text eq ((read_iff (i := ⟨1⟩) start.tail).mp seen)
    split at seen
    · rename_i mark
      obtain ⟨_,eq⟩ := binary_iff.mp mark
      rw [eq] at start
      exact .binary eq ((read_iff (i := ⟨2⟩) start.tail.tail).mp seen)
    · contradiction
  · intro lit
    cases lit with
    | text eq body =>
      rw [eq] at start
      simp only [decode,text_iff.mpr ⟨_,eq⟩,beq_self_eq_true,if_true]
      exact (read_iff (i := ⟨1⟩) start.tail).mpr body
    | binary eq body =>
      rw [eq] at start
      have first : text.front = 'b' := start.char
      simp [decode,first,binary_iff.mpr ⟨_,eq⟩]
      exact (read_iff (i := ⟨2⟩) start.tail.tail).mpr body

theorem decoded : (decode s).isOk ↔ ∃ bs, Literal s bs := by
  constructor
  · intro h
    cases e : decode s with
    | error _ => rw [e] at h; cases h
    | ok result => exact ⟨_,decode_iff.mp e⟩
  · rintro ⟨bs,lit⟩
    have ok : decode s = .ok bs.toArray := decode_iff.mpr (by simpa using lit)
    rw [ok]; rfl

open Vive.Surface (lex Site)

/-- The physical operand is one located token, including when the next
    token starts immediately after its closing quote. The following
    column counts source scalars, independently of decoded byte count. -/
theorem Token.scan (t : Token text payload) :
    Lexer.Scan path (.atPosition line col) (text.toList ++ rest) result ↔
      ∃ after, Lexer.Scan path (.atPosition line (col + text.length)) rest after ∧
        result = after.map ((Site.atPosition line col).token text :: ·) := by
  cases t.2 with
  | text eq body =>
    rw [eq,Lexer.Scan.quoted_iff (by decide) body.quoted,←eq,Lexer.advance_same line col t.1]
    rfl
  | binary eq body =>
    rw [eq,Lexer.Scan.binary_iff body.quoted,←eq,Lexer.advance_same line col t.1]
    rfl

/-- Exact scanner and decoder results for the complete source of a
    physical byte literal. -/
theorem source_iff :
    Token text data.toList ↔
      lex path text line = .ok #[(Site.atPosition line 1).token text,
        (Site.atPosition line (1 + text.length)).token "<eof>"] ∧ decode text = .ok data := by
  constructor
  · intro h
    refine ⟨Lexer.lex_ok_iff.mpr ?_, decode_iff.mpr h.2⟩
    rw [←List.append_nil text.toList, h.scan]
    exact ⟨_, .eof, rfl⟩
  · rintro ⟨found, value⟩
    have body := (Lexer.lex_located found).tokens.2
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
