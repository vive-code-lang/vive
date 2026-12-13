-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.CoreSyntax.Physical.Word
import ViveProofs.Text.Prefix

/-! The quoted-byte and big-endian spellings preserve the original
    quoted suffix. Their leading character distinguishes them from
    decimal and hexadecimal word numerals. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Grammar.ByteLiterals (Literal decode_iff)
open Vive.Core (wordLiteral?)
open Vive.Core.ByteLiterals (decode)

def Big (token : String) (bytes : List UInt8) :=
  ∃ tail, token.toList = 'b' :: 'e' :: '"' :: tail ∧ Grammar.ByteLiterals.Body true tail bytes

theorem Big.start (h : Big token bytes) : token.startsWith "be\"" :=
  let ⟨tail,eq,_⟩ := h
  (Text.startsWith_iff ..).mpr ⟨tail,eq⟩

private theorem byte_prefix {token : String} (h : token.toList = 'b' :: 'e' :: '"' :: tail) :
    ("b" ++ token.drop 2).toList = 'b' :: '"' :: tail := by
  change 'b' :: (token.drop 2).data = _
  rw [Text.drop_eq]
  change 'b' :: token.toList.drop 2 = _
  rw [h]; rfl

theorem Big.payload (h : Big token bytes) : Literal ("b" ++ token.drop 2) bytes :=
  let ⟨_,eq,body⟩ := h
  .binary (byte_prefix eq) body

theorem big_iff : Big token bytes ↔ token.startsWith "be\"" ∧ Literal ("b" ++ token.drop 2) bytes := by
  constructor
  · exact fun h => ⟨h.start,h.payload⟩
  · rintro ⟨start,value⟩
    obtain ⟨rest,e⟩ := (Text.startsWith_iff ..).mp start
    have prefix_ := byte_prefix (tail := rest) e
    cases value with
    | text mark _ => rw [prefix_] at mark; simp at mark
    | binary mark body =>
      rw [prefix_] at mark
      cases (List.cons.inj (List.cons.inj mark).2).2
      exact ⟨_,e,body⟩

private theorem other (h : s.toList = c::cs) (notDigit : c.isDigit = false) : wordLiteral? s = .ok none := by
  have first : s.front = c := by cases s; cases h; rfl
  simp [wordLiteral?,first,notDigit,pure,Except.pure]

theorem Big.external (h : Big token bytes) : wordLiteral? token = .ok none ∧ Vive.Core.ByteLiterals.quoted token = false := by
  obtain ⟨_,eq,_⟩ := h
  refine ⟨other eq (by decide),Bool.eq_false_iff.mpr ?_⟩
  intro start
  simp only [Vive.Core.ByteLiterals.quoted,Bool.or_eq_true,beq_iff_eq,Grammar.ByteLiterals.text_iff,
    Grammar.ByteLiterals.binary_iff,eq] at start
  simp at start

theorem unquoted (read : wordLiteral? s = .ok (some n)) : Vive.Core.ByteLiterals.quoted s = false := by
  apply Bool.eq_false_iff.mpr
  intro start
  simp only [Vive.Core.ByteLiterals.quoted,Bool.or_eq_true,beq_iff_eq,Grammar.ByteLiterals.text_iff,
    Grammar.ByteLiterals.binary_iff] at start
  rcases start with ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [other eq (by decide)] at read <;> cases read

theorem decode_list : decode text = .ok (List.toArray bytes) ↔ Literal text bytes := by
  rw [decode_iff,List.toList_toArray]

end ViveProofs.CoreSyntax.Physical.Tables
