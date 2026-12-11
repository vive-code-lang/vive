-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.WindowPlan
import Vive.Core.Reference.SlotTransfer

/-! Recover a loaned descriptor at every place of the resumed caller.
    Repeated inputs use the last write to their shared destination. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def writeback (slots : Slots) (ins outs : List Nat) (returned : Slots) : Slots :=
  SlotTransfer.restored slots (ins ++ outs) returned

def keptViews (before after_ : Slots) :=
  ∀ (i : Nat) (v : Borrow), before[i]? = some (some v.encode) → after_[i]? = some (some v.encode)

theorem keptViews.writeback (saved : Windows.Restored slots ins ret) (fresh : vacant slots outs) : keptViews slots (Lexical.writeback slots ins outs ret) := by
  intro i b h
  have bound := (Array.getElem?_eq_some_iff.mp h).1
  have apart : i ∉ outs := by
    intro hit
    have e := fresh i hit
    rw [h] at e
    cases e
  by_cases seen : i ∈ ins
  · obtain ⟨j,last⟩ := Analysis.ListCounts.Last.exists_of_mem seen
    have val := saved last.1 h
    rw [Lexical.writeback,SlotTransfer.restored_at (last.append apart) bound]
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,val]
  · rw [Lexical.writeback,SlotTransfer.outside (by simp [seen,apart]),h]

end Vive.Compiler.Correspondence.Lexical
