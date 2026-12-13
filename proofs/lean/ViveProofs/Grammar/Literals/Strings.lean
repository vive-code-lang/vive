-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Text.UTF8
import Vive.Source.PathLiteral

/-! Raw Unicode text and scalar escapes under S-LEX-001. -/
namespace ViveProofs.Grammar.Lexical

open Vive.Core.ByteLiterals (hex)

/-- Text must start with a quote and decode to UTF-8. -/
def stringLiteral (text : String) := text.front == '"' && (Vive.Core.ByteLiterals.decode text).isOk

/-- Every raw scalar is preserved. Escapes each emit one scalar, with
    Unicode escapes written as one or more hexadecimal digits inside braces. -/
inductive TextBody : List Char → List Char → Prop
  | close : TextBody ['"'] []
  | raw (mark : c ≠ '"') (line : c ≠ '\n') (slash : c ≠ '\\') (tail : TextBody cs xs) :
      TextBody (c :: cs) (c :: xs)
  | short (esc : ByteLiterals.Short c byte) (tail : TextBody cs xs) :
      TextBody ('\\' :: c :: cs) (Char.ofNat byte.toNat :: xs)
  | unicode (nonempty : ds ≠ []) (value : hexCode ds 0 = some n) (valid : n.isValidChar)
      (tail : TextBody cs xs) :
      TextBody ('\\' :: 'u' :: '{' :: (ds ++ '}' :: cs)) (Char.ofNat n :: xs)

def TextLiteral (text contents : String) := ∃ rest, text.toList = '"' :: rest ∧ TextBody rest contents.toList

private theorem digit_not_end (d : hex c = some n) : c ≠ '}' := by
  rintro rfl
  have no : hex '}' = none := by decide
  rw [no] at d
  contradiction

private theorem code_split (left : hexCode xs a = some n) (right : hexCode ys b = some m)
    (eq : xs ++ '}' :: after = ys ++ '}' :: rest) : xs = ys ∧ after = rest := by
  induction xs generalizing ys a b with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,(List.cons.inj eq).2⟩
    | cons c cs =>
      obtain ⟨_,digit,_⟩ := Option.bind_eq_some.mp right
      exact (digit_not_end digit (List.cons.inj eq).1.symm).elim
  | cons c cs ih =>
    obtain ⟨_,digit,more⟩ := Option.bind_eq_some.mp left
    cases ys with
    | nil => exact (digit_not_end digit (List.cons.inj eq).1).elim
    | cons d ds =>
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp right
      obtain ⟨rfl,same⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := ih more tail same
      exact ⟨rfl,rfl⟩

private theorem short_same (a : ByteLiterals.Short c b) (d : ByteLiterals.Short c byte) : b = byte :=
  Option.some.inj ((ByteLiterals.short_iff.mpr a).symm.trans (ByteLiterals.short_iff.mpr d))

private theorem short_utf8 (v : ByteLiterals.Short c byte) :
    String.utf8EncodeChar (Char.ofNat byte.toNat) = [byte] := by
  simp [ByteLiterals.Short] at v
  rcases v with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

private theorem unicode_inv (h : TextBody ('\\' :: 'u' :: '{' :: rest) ys) :
    ∃ ds tail n xs, rest = ds ++ '}' :: tail ∧ ys = Char.ofNat n :: xs ∧
      ds ≠ [] ∧ n.isValidChar ∧ hexCode ds 0 = some n ∧ TextBody tail xs := by
  cases h with
  | raw _ _ slash _ => contradiction
  | short esc _ => exact (esc.not_unicode rfl).elim
  | unicode live code valid tail => exact ⟨_,_,_,_,rfl,rfl,live,valid,code,tail⟩

private theorem TextBody.same (x : TextBody input xs) (y : TextBody input ys) : xs = ys := by
  induction x generalizing ys with
  | close => cases y <;> first | rfl | contradiction
  | raw mark line slash _ ih =>
    cases y with
    | close | short | unicode => contradiction
    | raw _ _ _ tail => rw [ih tail]
  | short esc _ ih =>
    cases y with
    | raw => contradiction
    | unicode => exact (esc.not_unicode rfl).elim
    | short esc' tail => rw [short_same esc esc', ih tail]
  | unicode _ code _ tail ih =>
    obtain ⟨_,_,_,_,source,rfl,_,_,val,more⟩ := unicode_inv y
    obtain ⟨rfl,rfl⟩ := code_split code val source
    rw [code] at val
    rw [Option.some.inj val, ih more]

theorem TextLiteral.unique (x : TextLiteral text a) (y : TextLiteral text b) : a = b := by
  obtain ⟨_,eq,body⟩ := x
  obtain ⟨_,r,other⟩ := y
  cases (List.cons.inj (eq.symm.trans r)).2
  exact String.ext (body.same other)

theorem TextBody.encoded (x : TextBody input xs) :
    ByteLiterals.Body false input (xs.flatMap String.utf8EncodeChar) := by
  induction x with
  | close => exact .endMark
  | raw mark line slash _ ih => exact .raw mark slash line ih
  | short esc _ ih =>
    rw [List.flatMap_cons,short_utf8 esc]
    exact .escaped esc ih
  | unicode live value valid _ ih => exact .unicode live value valid ih

theorem TextBody.quoted (b : TextBody input xs) : Lexer.ThroughQuote '"' input := b.encoded.quoted

private theorem of_encoded (h : ByteLiterals.Body mode input bytes) (text : mode = false) :
    ∃ xs, TextBody input xs := by
  induction h with
  | endMark => exact ⟨_,.close⟩
  | raw mark slash line _ ih => obtain ⟨_,tail⟩ := ih text; exact ⟨_,.raw mark line slash tail⟩
  | escaped esc _ ih => obtain ⟨_,tail⟩ := ih text; exact ⟨_,.short esc tail⟩
  | hex => contradiction
  | unicode live value valid _ ih => obtain ⟨_,tail⟩ := ih rfl; exact ⟨_,.unicode live value valid tail⟩

theorem TextLiteral.encoded (x : TextLiteral text value) :
    Vive.Core.ByteLiterals.decode text = .ok value.toUTF8.data := by
  obtain ⟨_,eq,body⟩ := x
  exact ByteLiterals.decode_iff.mpr (.text eq body.encoded)

/-- The bytes of any text spelling are the UTF-8 encoding of its
    scalar contents, including embedded zeroes. -/
theorem TextLiteral.bytes (x : TextLiteral text value) (y : ByteLiterals.Literal text payload) :
    value.toUTF8.data.toList = payload := by
  have hit := (ByteLiterals.decode_iff (bytes := payload.toArray)).mpr y
  rw [x.encoded] at hit
  exact congrArg Array.toList (Except.ok.inj hit)

theorem text_literal_iff (text : String) : stringLiteral text ↔ ∃ contents, TextLiteral text contents := by
  unfold stringLiteral
  rw [Bool.and_eq_true,beq_iff_eq,ByteLiterals.text_iff]
  constructor
  · rintro ⟨⟨_,head⟩,valid⟩
    cases hit : Vive.Core.ByteLiterals.decode text with
    | error => rw [hit] at valid; contradiction
    | ok bytes =>
      cases ByteLiterals.decode_iff.mp hit with
      | text mark body =>
        obtain ⟨xs,ok⟩ := of_encoded body rfl
        exact ⟨String.mk xs,_,mark,ok⟩
      | binary mark _ => rw [head] at mark; simp at mark
  · rintro ⟨_,lit⟩
    rw [lit.encoded]
    obtain ⟨_,mark,_⟩ := lit
    exact ⟨⟨_,mark⟩,rfl⟩

private theorem TextLiteral.path (x : TextLiteral text value) :
    Vive.Source.PathLiteral.quoted text = .ok value := by
  have head := (Bool.and_eq_true_iff.mp ((text_literal_iff text).mpr ⟨_,x⟩)).1
  simp only [Vive.Source.PathLiteral.quoted,head,↓reduceIte,x.encoded,Except.map]
  have eq := Text.UTF8.roundtrip value
  unfold String.fromUTF8? at eq
  unfold String.fromUTF8!
  split at eq
  · simp_all
  · contradiction

/-- A successful path decoder returns precisely the authored text's
    scalar contents. Byte literals cannot designate files. -/
theorem path_iff : Vive.Source.PathLiteral.quoted text = .ok value ↔ TextLiteral text value := by
  refine ⟨fun ok => ?_,TextLiteral.path⟩
  have valid : stringLiteral text := by
    unfold Vive.Source.PathLiteral.quoted at ok
    split at ok
    · rename_i head
      cases hit : Vive.Core.ByteLiterals.decode text <;> simp_all [stringLiteral,Except.map] <;> rfl
    · contradiction
  obtain ⟨_,lit⟩ := (text_literal_iff text).mp valid
  exact Except.ok.inj (lit.path.symm.trans ok) ▸ lit

/-- A hexadecimal Unicode escape requires at least one digit and a
    scalar value outside the surrogate interval. -/
theorem unicode_escape (s : List Char) (h : hexCode s 0 = some n) :
    stringLiteral (String.mk (['"', '\\', 'u', '{'] ++ s ++ ['}', '"'])) = true ↔
      s ≠ [] ∧ n.isValidChar := by
  rw [text_literal_iff]
  constructor
  · rintro ⟨_,rest,eq,body⟩
    cases (List.cons.inj eq).2
    obtain ⟨ds,_,v,_,src,_,live,valid,val,_⟩ := unicode_inv body
    obtain ⟨rfl,_⟩ := code_split h val src
    rw [h] at val
    exact ⟨live,Option.some.inj val ▸ valid⟩
  · rintro ⟨live,valid⟩
    exact ⟨String.mk [Char.ofNat n],_,rfl,.unicode live h valid .close⟩

end ViveProofs.Grammar.Lexical
