-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Slots
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Window
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Roles

/-! Typed named places and word literals share the storage-index
    syntax. Their lexical alphabets exclude the window delimiters. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Grammar (Rules Rule)
open Grammar.Rule (token ref literal)
local infixr:60 " ⋅ " => Rule.seq

def indexForm := Rule.alt (token "OPERAND-NAME") (token "WORD-LITERAL")
def windowForm := ref "place" ⋅ literal "[" ⋅ ref "storage-index" ⋅ literal "," ⋅ ref "storage-index" ⋅ literal "]"

structure Schema (g : Rules) : Prop where
  index : g.lookup "storage-index" = some indexForm
  window : g.lookup "storage-window" = some windowForm
  place : g.lookup "place" = some Ebnf.StorageOp.slot

instance : Decidable (Schema g) := decidable_of_iff (_ ∧ _ ∧ _)
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.index,h.window,h.place⟩⟩

def Index (w : String) := CoreSyntax.StorageOp.OperandName w ∨ ∃ k : UInt64, Physical.Numeral w k.toNat

theorem numeral (s : String) : vocabulary.token "WORD-LITERAL" s ↔ ∃ k : UInt64, Physical.Numeral s k.toNat := by
  simp only [←Physical.word_iff,vocabulary]
  cases Vive.Core.wordLiteral? s with
  | ok a => cases a <;> simp
  | error _ => simp

theorem index_iff (schema : Schema g) : Accepts g (ref "storage-index") ws ↔ ∃ s, ws = [s] ∧ Index s := by
  rw [reference schema.index,indexForm,choice,operandName_iff,token_iff]
  simp only [numeral,Index]
  constructor
  · rintro (⟨s,rfl,h⟩|⟨s,rfl,h⟩)
    · exact ⟨s,rfl,.inl h⟩
    · exact ⟨s,rfl,.inr h⟩
  · rintro ⟨s,rfl,h|h⟩
    · exact .inl ⟨s,rfl,h⟩
    · exact .inr ⟨s,rfl,h⟩

theorem Index.excludes (h : Index s) (mark : c ∈ ['[',',']) : c ∉ s.toList := by
  rcases h with h|⟨k,h⟩
  · simp at mark
    rcases mark with rfl|rfl <;>
      exact h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
  · apply h.excludes
    simp at mark
    rcases mark with rfl|rfl <;> unfold Physical.Alphabet Text.Digit <;> decide

def NamedSlots (d : Vive.Core.Proc) := ∀ s ∈ d.slots, CoreSyntax.StorageOp.OperandName s.name

theorem NamedSlots.named (h : NamedSlots d) (hit : Vive.Core.Check.slotIndex d w = .ok i) : CoreSyntax.StorageOp.OperandName w := by
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp ((Vive.Core.Check.slotIndex_iff ..).mp hit).1
  exact h s mem

theorem Bound.index (h : Bound d w v) (names : NamedSlots d) : Index w := by
  cases h with
  | slot _ place => exact .inl (names.named place.slot)
  | literal p => exact .inr ⟨_,p⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall
