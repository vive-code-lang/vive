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
open Vive.Core.ByteLiterals (decode decodePacked)

def Big (token : String) (bytes : List UInt8) :=
  ∃ tail, token.toList = 'b' :: 'e' :: '"' :: tail ∧ Grammar.ByteLiterals.Body true tail bytes

theorem Big.start (h : Big token bytes) : token.startsWith "be\"" :=
  let ⟨tail,eq,_⟩ := h
  (Text.startsWith_iff ..).mpr ⟨tail,eq⟩

theorem packed_iff : decodePacked token = .ok bytes ↔ Big token bytes.toList := by
  rw [decodePacked,Text.isPrefixOf_eq]
  by_cases pre : token.startsWith "be\""
  · obtain ⟨tail,eq⟩ := (Text.startsWith_iff ..).mp pre
    change token.toList = 'b' :: 'e' :: '"' :: tail at eq
    have input := Text.Suffix.start token
    rw [eq] at input
    rw [if_pos pre,Grammar.ByteLiterals.read_iff (i := ⟨3⟩) input.tail.tail.tail,Big,eq]
    simp
  · simp only [if_neg pre,reduceCtorEq,false_iff]
    exact fun lit => pre lit.start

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
