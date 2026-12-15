-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.ByteLiterals.Unicode
import ViveProofs.Grammar.Lexer.Locations
import ViveProofs.Text.Prefix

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

private theorem emit_scalar {emit : α → UInt8 → α} (acc : α) (c : Char) :
    pushScalar emit acc c = (String.utf8EncodeChar c).foldl emit acc := by
  unfold pushScalar
  split
  · rename_i small
    have narrow : c.val ≤ 127 := by change c.toNat ≤ 127; omega
    rw [String.utf8EncodeChar, if_pos narrow]
    rfl
  · rfl

private theorem Body.run {raw : List Char} {i : String.Pos} (h : Body octets raw payload) (at_ : Text.Suffix s i.byteIdx raw)
    {emit : α → UInt8 → α} (out : α) : fold.read s emit octets i out = .ok (payload.foldl emit out) := by
  induction h generalizing i out <;> rw [fold.read.eq_1]
  case endMark =>
    simp [current at_,exhausted at_.next_tail,pure,Except.pure]
  case raw mark ordinary line _ ih =>
    simp [current at_,mark,ordinary,line,emit_scalar,ih at_.next_tail,List.foldl_append]
  case escaped h _ ih =>
    simp [current at_,current at_.next_tail,h.not_hex,h.not_unicode,short_iff.mpr h,
      ih at_.next_tail.next_tail]
  case hex hi lo _ ih =>
    have high := at_.next_tail.next_tail
    have low := high.next_tail
    simp [current at_,current at_.next_tail,current high,current low,hex_iff.mpr hi,hex_iff.mpr lo,
      ih low.next_tail,octet]

  case unicode live val valid _ ih =>
    obtain ⟨stop, hit, after⟩ := read_unicode at_.next_tail.next_tail live val valid
    simp [current at_,current at_.next_tail,hit,emit_scalar,ih after,List.foldl_append]

private theorem of_read {emit : α → UInt8 → α} {i : String.Pos} (at_ : Text.Suffix s i.byteIdx raw)
    (seen : fold.read s emit octets i acc = .ok out) : ∃ bytes, Body octets raw bytes := by
  rw [fold.read.eq_1] at seen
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
  rw [←beq_iff_eq,Text.front_iff _ _ (by decide),List.head?_eq_some_iff]

theorem binary_iff : binary text ↔ ∃ cs, text.toList = 'b' :: '"' :: cs := by
  simp only [binary,Bool.and_eq_true,beq_iff_eq]
  exact Text.leading_pair (by decide) (by decide)

theorem Literal.quoted {text : String} (h : Literal text bytes) : quoted text := by
  cases h with
  | text eq _ => simp [Vive.Core.ByteLiterals.quoted,text_iff.mpr ⟨_,eq⟩]
  | binary eq _ => simp [Vive.Core.ByteLiterals.quoted,binary_iff.mpr ⟨_,eq⟩]

private theorem run_iff {emit : α → UInt8 → α} {i : String.Pos} (tail : Text.Suffix text i.byteIdx cs) :
    fold.read text emit mode i acc = .ok out ↔
      ∃ bs, Body mode cs bs ∧ out = bs.foldl emit acc := by
  constructor
  · intro h
    obtain ⟨_,valid⟩ := of_read tail h
    rw [valid.run tail] at h
    exact ⟨_,valid,Except.ok.inj h.symm⟩
  · rintro ⟨_,valid,rfl⟩
    exact valid.run tail acc

theorem read_iff {i : String.Pos} (tail : Text.Suffix text i.byteIdx cs) :
    fold.read text Array.push mode i #[] = .ok bytes ↔ Body mode cs bytes.toList := by
  rw [run_iff tail]
  cases bytes; simp

/-- Production decoding supplies exactly the bytes described by the
    scalar and escape rules, with no added terminator. -/
theorem fold_iff {emit : α → UInt8 → α} : fold text emit acc = .ok out ↔
    ∃ bs, Literal text bs ∧ out = bs.foldl emit acc := by
  have start := Text.Suffix.start text
  constructor
  · intro seen
    unfold fold at seen
    split at seen
    · rename_i mark
      obtain ⟨_,eq⟩ := text_iff.mp (beq_iff_eq.mp mark)
      rw [eq] at start
      obtain ⟨_,valid,e⟩ := (run_iff (i := ⟨1⟩) start.tail).mp seen
      exact ⟨_,.text eq valid,e⟩
    split at seen
    · rename_i mark
      obtain ⟨_,eq⟩ := binary_iff.mp mark
      rw [eq] at start
      obtain ⟨_,valid,e⟩ := (run_iff (i := ⟨2⟩) start.tail.tail).mp seen
      exact ⟨_,.binary eq valid,e⟩
    · contradiction
  · rintro ⟨_,lit,rfl⟩
    cases lit with
    | text eq body =>
      rw [eq] at start
      simp only [fold,text_iff.mpr ⟨_,eq⟩,beq_self_eq_true,if_true]
      exact body.run (i := ⟨1⟩) start.tail acc
    | binary eq body =>
      rw [eq] at start
      have first : text.front = 'b' := start.char
      simp [fold,first,binary_iff.mpr ⟨_,eq⟩]
      exact body.run (i := ⟨2⟩) start.tail.tail acc

theorem decode_iff : decode text = .ok bytes ↔ Literal text bytes.toList := by
  rw [decode,fold_iff]
  cases bytes; simp

theorem measure_iff : measure s start = .ok n ↔ ∃ bs, Literal s bs ∧ n = start + bs.length := by
  have size (bs : List UInt8) (k : Nat) : bs.foldl (fun n _ => n+1) k = k + bs.length := by
    induction bs generalizing k with
    | nil => simp
    | cons b bs ih => rw [List.foldl_cons,ih]; simp; omega
  simp only [Vive.Core.ByteLiterals.measure,fold_iff,size]

private theorem accepts {emit : α → UInt8 → α} :
    (fold s emit acc).isOk ↔ ∃ bs, Literal s bs := by
  have success (r : Vive.Core.Result α) : r.isOk ↔ ∃ n, r = .ok n := by
    cases r <;> simp [Except.isOk,Except.toBool]
  rw [success]
  simp only [fold_iff,exists_comm (α := α),exists_and_left,exists_eq,and_true]

theorem decoded : (decode s).isOk ↔ ∃ bs, Literal s bs := accepts

theorem measured : (measure s).isOk ↔ ∃ bs, Literal s bs := accepts

/-- A decoded literal cannot cross a physical line. -/
theorem Literal.token (h : Literal s bytes) : Token s bytes := by
  refine ⟨?_,h⟩
  cases h with
  | text eq body | binary eq body =>
    rw [eq]
    simpa [Lexer.SingleLine,Lexer.Run] using body.quoted.line (by decide)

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
  · exact fun h => (decode_iff.mp h.2).token

/-- The EBNF class for a physical byte operand. -/
def byteString (text : String) := (decode text).isOk

theorem byteString_iff : byteString text ↔ ∃ payload, Token text payload :=
  decoded.trans ⟨fun ⟨bs,h⟩ => ⟨bs,h.token⟩, fun ⟨bs,h⟩ => ⟨bs,h.2⟩⟩

end ViveProofs.Grammar.ByteLiterals
