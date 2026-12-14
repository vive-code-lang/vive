-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Homes
import Vive.Core.IR.Object.Proof

/-! Permissions of octet projections through shared storage. -/
namespace Vive.Core.WindowHomes

/-- A window on a shared traversal takes the existing octets of its
    lender. Such an edge cannot issue a temporary region. -/
theorem sharedStep_loan (source target : Ty) (tx : sharedStep target)
  (issue : (source.elementLoan? target records).isSome) :
    source.sharesOctets target := by
  obtain ⟨⟨n,t⟩,typed⟩ := Option.isSome_iff_exists.mp issue
  have dst := (Ty.elementLoan_spec typed).2.1
  unfold sharedStep at tx
  split at tx <;> try contradiction
  unfold Ty.readsOctets at tx
  split at tx <;> try contradiction
  all_goals
    simp [Ty.elementLoan?, Ty.wholeView] at typed
    split at typed <;> simp [guard,Option.bind_eq_some,Ty.viewsElement,Ty.isByteView,eq_comm (a:=Ty.octet)] at typed
  all_goals try solve | rw [typed.1.1]; rfl | rw [typed.1]; rfl
  all_goals
    rename_i count elem eq
    rw [typed.2.1] at eq
    unfold Ty.referent at eq
    split at eq <;> rw [eq] <;> rfl

theorem sharesOctets_read (h : Ty.sharesOctets source target) : target.isWindow ∧ !target.isExclusiveView := by
  unfold Ty.sharesOctets Ty.readsOctets at h
  split at h <;> first | contradiction | exact ⟨rfl,rfl⟩

end Vive.Core.WindowHomes
