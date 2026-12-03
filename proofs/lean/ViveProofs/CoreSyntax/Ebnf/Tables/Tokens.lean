-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Tables.Shapes
import ViveProofs.CoreSyntax.Ebnf.ByteLayout
import ViveProofs.CoreSyntax.Physical.Tables.Entry

/-! Table literals are single lexical items even when a quoted
    spelling yields several bytes. -/
namespace ViveProofs.CoreSyntax.Ebnf.Tables
open Grammar.Rule (token)
open Grammar.ByteLiterals (Literal)
open Vive.Core.ByteLiterals (decode)
open Physical.Tables (Big Entry)

private theorem decoded : (decode s).isOk ↔ ∃ bs, Literal s bs := by
  constructor
  · intro h
    cases e : decode s with
    | error _ => rw [e] at h; cases h
    | ok result => exact ⟨_,Grammar.ByteLiterals.decode_iff.mp e⟩
  · rintro ⟨bs,lit⟩; rw [Physical.Tables.decode_list.mpr lit]; rfl

theorem quoted : Accepts g (token "QUOTED-BYTES") ws ↔ ∃ s bytes, ws = [s] ∧ Literal s bytes := by
  constructor
  · intro h
    cases h with
    | token ok =>
      obtain ⟨bs,lit⟩ := decoded.mp ok
      exact ⟨_,bs,rfl,lit⟩
  · rintro ⟨_,_,rfl,lit⟩; exact .token (decoded.mpr ⟨_,lit⟩)

theorem endian : Accepts g (token "BE-QUOTED-BYTES") ws ↔ ∃ s bytes, ws = [s] ∧ Big s bytes := by
  constructor
  · intro h
    cases h with
    | token ok =>
      obtain ⟨start,success⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨bs,lit⟩ := decoded.mp success
      exact ⟨_,bs,rfl,Physical.Tables.big_iff.mpr ⟨start,lit⟩⟩
  · rintro ⟨_,_,rfl,lit⟩
    exact .token (Bool.and_eq_true_iff.mpr ⟨lit.start,decoded.mpr ⟨_,lit.payload⟩⟩)

def Value (s : String) := (∃ w : UInt64, Physical.Numeral s w.toNat) ∨ (∃ bs, Big s bs) ∨ ∃ bs, Literal s bs

private theorem singleton : Accepts [] (token k) [s] ↔ vocabulary.token k s := by
  constructor
  · intro h; cases h; assumption
  · intro h; exact .token h

instance : Decidable (Value s) :=
  decidable_of_iff (vocabulary.token "WORD-LITERAL" s ∨ vocabulary.token "BE-QUOTED-BYTES" s ∨ vocabulary.token "QUOTED-BYTES" s) (by
    rw [← singleton,← singleton,← singleton]
    simp [word_literal_iff,endian,quoted,Value])

theorem value (h : Entry wd s vals) : Value s := by
  cases h with
  | one src _ =>
    rcases src with lit | ⟨_,be,_⟩
    · exact .inl ⟨_,lit⟩
    · exact .inr (.inl ⟨_,be⟩)
  | bytes lit => exact .inr (.inr ⟨_,lit⟩)

theorem Rules.entry_iff (r : Rules g) (ws) : Accepts g word_ ws ↔ ∃ s, Value s ∧ ws = [s] := by
  rw [reference (r.forms "table-entry" entry (by simp [shapes])),choice,choice,word_literal_iff,endian,quoted]
  constructor
  · rintro (⟨_,_,e,lit⟩ | ⟨_,_,e,be⟩ | ⟨_,_,e,s⟩)
    · exact ⟨_,.inl ⟨_,lit⟩,e⟩
    · exact ⟨_,.inr (.inl ⟨_,be⟩),e⟩
    · exact ⟨_,.inr (.inr ⟨_,s⟩),e⟩
  · rintro ⟨_,(⟨_,lit⟩ | ⟨_,be⟩ | ⟨_,s⟩),rfl⟩
    · exact .inl ⟨_,_,rfl,lit⟩
    · exact .inr (.inl ⟨_,_,rfl,be⟩)
    · exact .inr (.inr ⟨_,_,rfl,s⟩)

end ViveProofs.CoreSyntax.Ebnf.Tables
