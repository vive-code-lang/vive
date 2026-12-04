-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Lifetimes
import ViveProofs.Typing.Producer.Generated

/-! The lifetime plan selects only local loan descriptors. Its storage
    table associates a release with an actual lend in the lexical
    input. The slot layout survives placement and publication. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core Check Typing
variable {checked : Checked} {o : Admission.Origin} {s : Path o}

private theorem Path.loans_layout (made : o.Frame q s.candidate) :
    Admission.layout (ValueInputs.bodyScope s.placed.decl) = Admission.layout q.decl := by
  have kept := made.layout s.read
  have aligned := Admission.Body.elaborate_layout (callees:=o.batch.callees) (quiet:=o.batch.withoutErr)
    (Admission.resolveBody_layout s.read)
  have same := congrArg Admission.layout (s.placed.elaborate_frame (callees:=o.batch.callees) (quiet:=o.batch.withoutErr))
  exact (Admission.bodyScope_layout _).trans (same.symm.trans (aligned.trans kept.symm))

private theorem Path.loans_width (made : o.Frame q s.candidate) :
    s.loanPlan.slots.size = (env p q.decl plan).slots.size := by
  have eq := Admission.layout_size (s.loans_layout made)
  change (ValueInputs.bodyScope s.placed.decl).slots.toArray.size = q.decl.slots.toArray.size
  simpa using eq

private theorem Path.loans_type (made : o.Frame q s.candidate) (i : Nat) :
    s.loanPlan.slots[i]!.ty = (env p q.decl plan).ty i := by
  have eq := Admission.layout_ty (s.loans_layout made) i
  change (ValueInputs.bodyScope s.placed.decl).slots.toArray[i]!.ty = _
  simp only [Env.ty,Env.slot,env,getElem!_def,List.getElem?_toArray] at *
  cases hit : q.decl.slots[i]? <;> simpa only [hit,Option.getD_none,Option.getD_some] using eq

theorem Path.local_loan (made : o.Frame q s.candidate) (hit : i ∈ s.loanPlan.locals) :
    let g := env p q.decl plan
    g.caller.args.length ≤ i ∧ i < g.slots.size ∧ (g.ty i).isLoan := by
  obtain ⟨local_,bound,loan⟩ := LoanLiveness.local_loan hit
  have args := congrArg (fun t : Proc => t.args.length) made.signature_frame
  simp only [Signature.frame,List.length_map] at args
  exact ⟨args.symm ▸ local_,(s.loans_width made) ▸ bound,(s.loans_type made i) ▸ loan⟩

theorem Path.lender {i : Nat} {root : LoanLiveness.Lender} (hit : s.loanPlan.lenders[i]? = some root) :
    ∃ (pc y n : Nat), s.code[pc]? = some (.step root.issue y n) ∧ root.issue.lend? = some (i,root.root) := by
  obtain ⟨pc,y,n,found,pair⟩ := LoanLiveness.lender hit
  have bound := (Array.getElem?_eq_some_iff.mp found).1
  have line := getElem?_pos s.placed.decl.body pc (s.placedWidth ▸ bound)
  have at_ := Fields.atIndex s.decoded.length (get found line)
  obtain ⟨_,_,bad|bad⟩ | located := Fields.Origin.operation at_
  · rw [bad] at pair; contradiction
  · rw [bad] at pair; contradiction
  obtain ⟨k,y,n,found⟩ := located
  exact ⟨k,y,n,found,pair⟩

def Path.lenders (s : Path o) (g : Env) :=
  ∀ {pc i root y n : Nat} {op : Op}, s.code[pc]? = some (.step op y n) → op.lend? = some (i,root) → HasOperands g op

private theorem Path.release_type (made : o.Frame q s.candidate) (typed : s.lenders (env p q.decl plan))
    (issued : Loans.Release s.loanPlan loc item) (action_ : item.1 = .step op 0 0) :
    HasOperands (env p q.decl plan) op ∧ OperandScope.Immediate (env p q.decl plan) op := by
  cases issued with
  | end_ mask =>
    cases (IR.Instruction.step.inj action_).1
    refine ⟨?_,True.intro⟩
    exact LoanLiveness.end_operands (fun _ mem => s.local_loan made (List.mem_filter.mp mem).1)
  | returned i root found =>
    cases (IR.Instruction.step.inj action_).1
    refine ⟨?_,?_⟩
    · obtain ⟨pc,y,n,source_,pair⟩ := s.lender found
      rw [s.loans_type made i]
      exact LoanLiveness.return_operands pair (typed source_ pair)
    · unfold LoanLiveness.restore
      split <;> trivial

theorem Route.generated (ok : o.Produces p concrete excluded checked) (made : o.Frame q s.candidate)
    (typed : s.lenders (env checked q.decl plan)) (path : Route s i (pair (.step op y n) row)) :
    (HasOperands (env checked q.decl plan) op ∧ OperandScope.Immediate (env checked q.decl plan) op) ∨ ∃ (pc yes no : Nat), s.code[pc]? = some (.step op yes no) := by
  cases path with
  | placed site => exact Path.field_operands ok made site
  | lifetime _ _ _ _ _ _ _ _ _ inserted => exact .inl (s.release_type made typed inserted rfl)

end ViveProofs.Diagnostics.Sites
