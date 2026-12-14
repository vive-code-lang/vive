-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Tables.Shapes
import ViveProofs.CoreSyntax.Ebnf.ByteLayout
import ViveProofs.CoreSyntax.Physical.Tables.Entry

/-! Table literals are single lexical items even when a quoted
    spelling yields several bytes. -/
namespace ViveProofs.CoreSyntax.Ebnf.Tables
open Grammar.Rule (token)
open Grammar.ByteLiterals (Literal)
open Vive.Core.ByteLiterals (decode decodePacked)
open Physical.Tables (Big Entry)

private theorem literal_token (f : String → Except String (Array UInt8)) (shape : String → List UInt8 → Prop)
    (lexical : ∀ s, vocabulary.token k s = (f s).isOk)
    (read : ∀ s bs, f s = .ok bs ↔ shape s bs.toList) :
    Accepts g (token k) ws ↔ ∃ s bs, ws = [s] ∧ shape s bs := by
  simp only [token_iff,lexical,isOk_iff,read]
  constructor
  · rintro ⟨s,w,a,h⟩; exact ⟨s,_,w,h⟩
  · rintro ⟨s,a,w,h⟩; exact ⟨s,w,a.toArray,by simpa⟩

theorem quoted : Accepts g (token "QUOTED-BYTES") ws ↔ ∃ s bytes, ws = [s] ∧ Literal s bytes :=
  literal_token decode Literal (fun _ => rfl) fun _ _ => Grammar.ByteLiterals.decode_iff

theorem endian : Accepts g (token "BE-QUOTED-BYTES") ws ↔ ∃ s bytes, ws = [s] ∧ Big s bytes :=
  literal_token decodePacked Big (fun _ => rfl) fun _ _ => Physical.Tables.packed_iff

private theorem table_word_iff : Accepts g (token "TABLE-WORD") ws ↔
    ∃ text w, ws = [text] ∧ Physical.TableNumeral text (UInt64.toNat w) :=
  numeral_token Vive.Source.tableWord? Physical.TableNumeral (fun _ => rfl) fun _ _ => Physical.tableWord_iff

def Value (s : String) := (∃ w : UInt64, Physical.TableNumeral s w.toNat) ∨ (∃ bs, Big s bs) ∨ ∃ bs, Literal s bs

private theorem singleton : Accepts [] (token k) [s] ↔ vocabulary.token k s := by
  constructor
  · intro h; cases h; assumption
  · intro h; exact .token h

instance : Decidable (Value s) :=
  decidable_of_iff (vocabulary.token "TABLE-WORD" s ∨ vocabulary.token "BE-QUOTED-BYTES" s ∨ vocabulary.token "QUOTED-BYTES" s) (by
    rw [← singleton,← singleton,← singleton]
    simp [table_word_iff,endian,quoted,Value])

theorem value (h : Entry wd s vals) : Value s := by
  cases h with
  | one src _ =>
    rcases src with lit | ⟨_,be,_⟩
    · exact .inl ⟨_,lit⟩
    · exact .inr (.inl ⟨_,be⟩)
  | bytes lit => exact .inr (.inr ⟨_,lit⟩)

theorem Rules.entry_iff (r : Rules g) (ws) : Accepts g word_ ws ↔ ∃ s, Value s ∧ ws = [s] := by
  rw [reference (r.forms "table-entry" entry (by simp [shapes])),choice,choice,table_word_iff,endian,quoted]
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
