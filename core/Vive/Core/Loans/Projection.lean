-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation
import Vive.Core.Loans.State

namespace Vive.Core

@[inline] def PlacePath.loanField (p : PlacePath) := p.fieldsRev.getLast?.map LoanField.member

def SlotState.apart (s : SlotState) (r : FieldRange) : Bool :=
  match s with
  | .borrowed _ (some (.range prior)) => prior.apart r
  | _ => false

def FieldRange.available (r : FieldRange) (s : Array SlotState) (i : Nat) :=
  s.all fun slot => !slot.retains i || slot.apart r

theorem FieldRange.available_iff {r : FieldRange} :
    r.available s i ↔ ∀ loan ∈ s.toList, i ∈ loan.parents → loan.apart r := by
  have allow (a b : Bool) : (a = false ∨ b = true) ↔ (a = true → b = true) := by cases a <;> simp
  simp [available,←Array.all_toList,SlotState.mem_parents,allow]

/-- An overlapping lender may only supply a disjoint field of the
    same typed descriptor. A read of the whole parent stays blocked. -/
def Op.projectsApart (op : Op) (i : Nat) (loan : SlotState) : Prop :=
  match op with
  | .object (.project _ src _ pr) => i = src ∧ loan.apart pr.range
  | _ => False

instance : Decidable (Op.projectsApart op i loan) := by unfold Op.projectsApart; split <;> infer_instance

end Vive.Core
