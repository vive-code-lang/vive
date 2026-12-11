-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans
import Vive.Core.Loans.Windows

/-! The search through physical field homes covers the same named lenders. -/
namespace Vive.Core
namespace WindowHomes

theorem named (h : WindowHomes) (mem : i ∈ roots) : i ∈ h.lenders window roots size := by
  unfold lenders
  split <;> try assumption
  split <;> try assumption
  split <;> simp_all

theorem field {h : WindowHomes} (mem : i ∈ h.lenders window roots size) (other : i ∉ roots) :
    window ∧ ∃ root, roots = [root] ∧ h.owner (h.ty root) ∧ h.owner (h.ty i) ∧ h.beneath root i := by
  unfold lenders at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  split at mem <;> simp_all

theorem accepts_sound {h : WindowHomes} (ok : h.accepts window s roots i) : Covers h window s roots i := by
  unfold accepts at ok
  dsimp only at ok
  split at ok
  · rename_i direct
    have path := CoveredBy.accepts_sound direct
    clear direct ok
    induction path with
    | named mem => exact .named (h.named mem)
    | projection loan at_ _ ih => exact .projection loan at_ ih
    | choices loan at_ _ ih => exact .choices loan at_ ih
  exact CoveredBy.accepts_sound (Bool.and_eq_true_iff.mp ok).2

end WindowHomes
end Vive.Core
