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

private theorem window_no_element (source target : Ty) (w : source.isWindow) :
    source.elementLoan? target records = none := by
  have no : source.wholeView target = false := by
    unfold Ty.wholeView
    split <;> try rfl
    split <;> try rfl
    all_goals cases source <;> first | contradiction | rfl
  unfold Ty.elementLoan?
  rw [no]
  cases source <;> first | contradiction | rfl

/-- Every element loan on the path must share the
    original octets, even when the result has several possible lenders. -/
theorem sharedPath_loan {h : WindowHomes} (tx : h.sharedPath s i)
    (parent : p ∈ CoveredBy.Search.parentsOf s i)
    (issue : ((h.ty p).elementLoan? (h.ty i) records).isSome) :
    (h.ty p).sharesOctets (h.ty i) := by
  rcases Bool.or_eq_true_iff.mp tx with plain | through
  · exact sharedStep_loan _ _ plain issue
  have w := List.all_eq_true.mp (Bool.and_eq_true_iff.mp through).2 _ parent
  rw [window_no_element _ _ w] at issue
  contradiction

end Vive.Core.WindowHomes
