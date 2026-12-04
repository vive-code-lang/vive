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
  ∃ text, token.toList = 'b'::'e'::text.toList ∧ Literal text bytes

theorem quoted (h : Literal text bytes) : text.startsWith "\"" :=
  let ⟨body,start,_⟩ := h
  (Text.startsWith_iff ..).mpr ⟨body,start⟩

theorem Big.start (h : Big token bytes) : token.startsWith "be\"" := by
  obtain ⟨s,e,body,lead,_⟩ := h
  apply (Text.startsWith_iff ..).mpr
  refine ⟨body,?_⟩
  rw [e,lead]; rfl

theorem Big.payload (h : Big token bytes) : Literal (token.drop 2) bytes := by
  obtain ⟨s,e,lit⟩ := h
  have eq : token.drop 2 = s := by
    apply String.ext
    rw [Text.drop_eq]
    change (token.toList.drop 2) = s.toList
    rw [e]; rfl
  rw [eq]; exact lit

theorem big_iff : Big token bytes ↔ token.startsWith "be\"" ∧ Literal (token.drop 2) bytes := by
  constructor
  · exact fun h => ⟨h.start,h.payload⟩
  · rintro ⟨start,value⟩
    obtain ⟨rest,e⟩ := (Text.startsWith_iff ..).mp start
    refine ⟨token.drop 2,?_,value⟩
    change token.data = 'b'::'e'::(token.drop 2).data
    rw [Text.drop_eq]
    change token.toList = 'b'::'e'::token.toList.drop 2
    rw [e]; rfl

private theorem other (h : s.toList = c::cs) (notDigit : c.isDigit = false) : wordLiteral? s = .ok none := by
  have first : s.front = c := by cases s; cases h; rfl
  simp [wordLiteral?,first,notDigit,pure,Except.pure]

theorem Big.external (h : Big token bytes) : wordLiteral? token = .ok none ∧ token.startsWith "\"" = false := by
  obtain ⟨s,e,lit⟩ := h
  refine ⟨other e (by decide),Bool.eq_false_iff.mpr ?_⟩
  intro start
  obtain ⟨cs,f⟩ := (Text.startsWith_iff ..).mp start
  rw [e] at f
  exact (show 'b' ≠ '"' by decide) (List.cons.inj f).1

theorem unquoted (read : wordLiteral? s = .ok (some n)) : s.startsWith "\"" = false := by
  apply Bool.eq_false_iff.mpr
  intro start
  obtain ⟨cs,f⟩ := (Text.startsWith_iff ..).mp start
  rw [other (c := '"') f (by decide)] at read
  cases read

theorem decode_list : decode text = .ok (List.toArray bytes) ↔ Literal text bytes := by
  rw [decode_iff,List.toList_toArray]

end ViveProofs.CoreSyntax.Physical.Tables
