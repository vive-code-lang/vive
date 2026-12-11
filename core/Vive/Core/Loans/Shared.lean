-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Homes
import Vive.Core.IR.Object.Proof
import Vive.Core.Loans.Octets

/-! Permissions of octet projections through shared storage. -/
namespace Vive.Core.WindowHomes

/-- A dense or element loan on such a traversal resolves to immutable
    storage. A materialized loan cannot cross between two allowed slots. -/
theorem sharedStep_loan (source target : Ty) (sx : sharedStep source) (tx : sharedStep target)
  (issue : source.lendsOctets target ∨ (source.elementLoan? target records).isSome) :
    source.sharesOctets target := by
  rcases issue with issue | issue
  · rcases Ty.octet_view issue with ⟨_,shared⟩ | ⟨rfl,_⟩
    · exact shared
    contradiction
  obtain ⟨⟨n,t⟩,typed⟩ := Option.isSome_iff_exists.mp issue
  have dst := (Ty.elementLoan_spec typed).2.1
  unfold sharedStep at tx
  split at tx <;> try contradiction
  all_goals
    simp [Ty.elementLoan?, Ty.wholeView] at typed
    split at typed <;> simp [guard,Option.bind_eq_some] at typed
  all_goals try contradiction
  all_goals try solve | rw [← typed.1.1]; rfl
  all_goals
    rename_i count elem eq
    have byte : elem = Ty.octet := by
      first
      | exact typed.2.1.1
      | by_cases h : Ty.octet = elem
        · exact h.symm
        · exact (typed.2.1 h).1
    rw [byte] at eq
    unfold sharedStep at sx
    split at sx <;> try contradiction
    simp only [Ty.referent] at eq
    rw [eq]; rfl

theorem sharesOctets_read (h : Ty.sharesOctets source target) : target.isWindow ∧ !target.isExclusiveView := by
  simp only [Ty.sharesOctets,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  rcases h.1 with rfl | rfl <;> exact ⟨rfl,rfl⟩

end Vive.Core.WindowHomes
