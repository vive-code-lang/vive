-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Creation.Journal
import Vive.Core.Reference.Library.SharedCell.Memory

/-! A complete creation makes one allocation attempt. Its one
    element stays reserved only when the provider takes the cell. -/
namespace Vive.Core.Reference.Library.SharedCell.Creation

open Provider (Oracle)
open Provider.Shared (Bank)
variable {oracle : Oracle σ} {bank : σ → Bank} {c : Certificate p q}

abbrev Contract (c : Certificate p q) (oracle : Oracle σ) (bank : σ → Bank) (item : Value) :=
  Honored c.ready.callee.decl symbol (sent item) oracle bank

def charged (m : Memory) (ok : Bool) :=
  {m with attempts := m.attempts + 1,held := if ok then m.held+1 else m.held}

private theorem reservation : reserved policy m = charged m (offered policy m) := rfl
private theorem unborrowed : Unborrowed (sent v) := by simp [Unborrowed,sent,full]

theorem Journal.account (s : Honored d symbol (sent item) oracle bank)
    (log : Journal oracle bank ty policy m item h (.returned ok slots) mem k events) :
    mem = charged m ok := by
  cases log with
  | denied no => rw [reservation,no]
  | refused yes reply _ =>
    have cur := s.memory unborrowed reply
    simp only [reject] at cur
    rw [cur,reservation,yes]
    simp [charged,dispose]
  | issued yes reply _ _ =>
    have cur := s.memory unborrowed reply
    simp only [accept] at cur
    rw [cur,reservation,yes]

theorem Certificate.balance (s : Contract c oracle bank item)
    (run : Returned p q oracle policy item m h (.returned ok slots) mem k) :
    mem = charged m ok := by
  obtain ⟨_,j⟩ := (Certificate.returns (c := c) s.staged).mp run
  exact j.account s

end Vive.Core.Reference.Library.SharedCell.Creation
