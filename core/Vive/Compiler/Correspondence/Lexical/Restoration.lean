-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.WindowPlan
import Vive.Core.Range.Restoration

/-! Recover a loaned descriptor at every place of the resumed caller.
    Repeated inputs use the last write to their shared destination. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def writeback (slots : Slots) (ins outs : List Nat) (returned : Slots) : Slots :=
  let actuals := ins ++ outs
  restoreArgs (moveArgs slots actuals) actuals returned

def keptViews (before after_ : Slots) :=
  ∀ (i : Nat) (v : Borrow), before[i]? = some (some v.encode) → after_[i]? = some (some v.encode)

private theorem last {ins : List Nat} (h : i ∈ ins) : ∃ front after_, ins = front++i::after_ ∧ i ∉ after_ := by
  induction ins with
  | nil => cases h
  | cons k ks ih =>
    by_cases hit : i ∈ ks
    · obtain ⟨before,after_,rfl,more⟩ := ih hit
      exact ⟨k::before,after_,rfl,more⟩
    · obtain rfl := (List.mem_cons.mp h).resolve_right hit
      exact ⟨[],ks,rfl,hit⟩

theorem keptViews.writeback (saved : Windows.Restored slots ins ret) (fresh : vacant slots outs) : keptViews slots (Lexical.writeback slots ins outs ret) := by
  intro i b h
  have bound := (Array.getElem?_eq_some_iff.mp h).1
  have apart : i ∉ outs := by
    intro hit
    have e := fresh i hit
    rw [h] at e
    cases e
  by_cases seen : i ∈ ins
  · obtain ⟨left,right,rfl,none⟩ := last seen
    have val := saved (j := left.length) (by simp) h
    unfold Lexical.writeback
    simp only [List.append_assoc,List.cons_append]
    rw [Range.restore_last_actual _ _ _ _ _ (by simpa [moveArgs_size]) (by simp [none,apart])]
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,val]
  · rw [Lexical.writeback,Range.call_other _ _ _ _ (by simp [seen,apart]),h]

end Vive.Compiler.Correspondence.Lexical
