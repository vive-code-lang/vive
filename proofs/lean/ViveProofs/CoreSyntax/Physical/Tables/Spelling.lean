-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Word
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.CoreSyntax.Physical.Word
import ViveProofs.Text.Prefix

/-! The quoted-byte and big-endian spellings preserve the original
    quoted suffix. Their leading character distinguishes them from
    unquoted integers. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Grammar.ByteLiterals (Literal decode_iff)
open Vive.Source (tableWord?)
open Vive.Core.ByteLiterals (decode packed decodePacked)

def Big (token : String) (bytes : List UInt8) :=
  ∃ tail, token.toList = 'b' :: 'e' :: '"' :: tail ∧ Grammar.ByteLiterals.Body true tail bytes

theorem prefix_iff (s : String) : packed s ↔ ∃ tail, s.toList = 'b' :: 'e' :: '"' :: tail := by
  simp only [packed,Bool.and_eq_true,beq_iff_eq]
  change (s.front = 'b' ∧ s.get ⟨'b'.utf8Size⟩ = 'e') ∧ _ ↔ _
  rw [Text.leading_pair (by decide) (by decide)]
  exact Text.prefix_char (s := s) ['b','e'] (c := '"') (by decide)

theorem packed_iff : decodePacked token = .ok bytes ↔ Big token bytes.toList := by
  rw [decodePacked]
  by_cases pre : packed token
  · obtain ⟨tail,eq⟩ := (prefix_iff token).mp pre
    have input := Text.Suffix.start token
    rw [eq] at input
    rw [if_pos pre,Grammar.ByteLiterals.read_iff (i := ⟨3⟩) input.tail.tail.tail,Big,eq]
    simp
  · simp only [if_neg pre,reduceCtorEq,false_iff]
    exact fun ⟨tail,eq,_⟩ => pre ((prefix_iff token).mpr ⟨tail,eq⟩)

private theorem other (h : s.toList = c::cs) (notDigit : c.isDigit = false) : tableWord? s = .ok none := by
  have first : s.front = c := by cases s; cases h; rfl
  simp [tableWord?,Vive.Core.readWord?,first,notDigit,pure,Except.pure]

theorem Big.external (h : Big token bytes) : tableWord? token = .ok none ∧ Vive.Core.ByteLiterals.quoted token = false := by
  obtain ⟨_,eq,_⟩ := h
  refine ⟨other eq (by decide),Bool.eq_false_iff.mpr ?_⟩
  intro start
  simp only [Vive.Core.ByteLiterals.quoted,Bool.or_eq_true,beq_iff_eq,Grammar.ByteLiterals.text_iff,
    Grammar.ByteLiterals.binary_iff,eq] at start
  simp at start

theorem unquoted (read : tableWord? s = .ok (some n)) : Vive.Core.ByteLiterals.quoted s = false := by
  apply Bool.eq_false_iff.mpr
  intro start
  simp only [Vive.Core.ByteLiterals.quoted,Bool.or_eq_true,beq_iff_eq,Grammar.ByteLiterals.text_iff,
    Grammar.ByteLiterals.binary_iff] at start
  rcases start with ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [other eq (by decide)] at read <;> cases read

theorem decode_list : decode text = .ok (List.toArray bytes) ↔ Literal text bytes := by
  rw [decode_iff,List.toList_toArray]

end ViveProofs.CoreSyntax.Physical.Tables
