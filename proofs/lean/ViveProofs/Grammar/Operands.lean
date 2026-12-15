-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots.Names
import ViveProofs.Grammar.Identifier

/-! Protected role operands keep their original public labels. -/
namespace ViveProofs.Grammar.Lexical
open Vive.SourceSlots

def QuotedOperand (word : String) := word = "`else`" ∨ word = "`true`" ∨ word = "`false`"

instance : Decidable (QuotedOperand word) := by unfold QuotedOperand; infer_instance

theorem quotedOperand_iff (word : String) : (operandLabel? word).isSome ↔ QuotedOperand word := by
  rw [operandLabel?,List.lookup_isSome_iff]
  simp [protectedLabels,protectedNames,QuotedOperand]

theorem operandRoot_iff (word : String) : operandRoot word ↔ Name word true ∨ QuotedOperand word := by
  simp only [operandRoot,Bool.or_eq_true,name_iff,quotedOperand_iff]

theorem QuotedOperand.front (quoted : QuotedOperand word) : word.front = '`' := by
  rcases quoted with rfl|rfl|rfl <;> rfl

theorem QuotedOperand.excludes (quoted : QuotedOperand word) (invalid : ¬ Subsequent c true)
    (tick : c ≠ '`') : c ∉ word.toList := by
  have letters : word.toList.all (fun d => d == '`' || d.isAlpha) := by
    rcases quoted with rfl|rfl|rfl <;> decide
  intro mem
  obtain first|alpha := Bool.or_eq_true_iff.mp (List.all_eq_true.mp letters c mem)
  · exact tick (beq_iff_eq.mp first)
  · exact invalid (.inl ((initial_iff c).mp (Bool.or_eq_true_iff.mpr (.inl alpha))))

theorem operand_roundtrip (name : String) (plain : name.front ≠ '`') : operandLabel (operandName name) = name := by
  by_cases hit : (protectedNames.lookup name).isSome
  · rw [List.lookup_isSome_iff] at hit
    simp [protectedNames] at hit
    rcases hit with rfl|rfl|rfl <;> rfl
  have unquoted : ¬(operandLabel? name).isSome := fun h => plain ((quotedOperand_iff name).mp h).front
  simp [operandName,operandLabel,Option.not_isSome_iff_eq_none.mp hit,Option.not_isSome_iff_eq_none.mp unquoted]

end ViveProofs.Grammar.Lexical
