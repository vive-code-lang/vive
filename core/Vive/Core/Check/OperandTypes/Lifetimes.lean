-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LoanLiveness
import Vive.Core.Typing.Traversal
import Std.Data.HashMap.Lemmas

/-! A lifetime plan ends local loans. Every storage parent named
    by the plan comes from a lend in its input code. -/
namespace Vive.Core.Check.LoanLiveness
open Typing

private theorem collected {prior : Std.HashMap Nat Nat} {xs : List Instr} {v parent : Nat}
    (hit : (xs.foldl collectLender prior)[v]? = some parent) :
    prior[v]? = some parent ∨ ∃ op y n, .step op y n ∈ xs ∧ op.lend? = some (v,parent) := by
  induction xs generalizing prior with
  | nil => exact .inl hit
  | cons ins tail ih =>
    obtain old | ⟨op,y,n,found,pair⟩ := ih hit
    · unfold collectLender at old
      split at old <;> try exact .inl old
      split at old <;> try exact .inl old
      rw [Std.HashMap.getElem?_insert] at old
      split at old
      · rename_i same
        cases eq_of_beq same
        cases Option.some.inj old
        exact .inr ⟨_,_,_,.head _,by assumption⟩
      exact .inl old
    exact .inr ⟨op,y,n,.tail _ found,pair⟩

theorem lender {v parent : Nat} (hit : (plan callee quiet d code).lenders[v]? = some parent) :
    ∃ (pc y n : Nat) (op : Op), code[pc]? = some (.step op y n) ∧ op.lend? = some (v,parent) := by
  change (code.foldl collectLender {})[v]? = some parent at hit
  rw [←Array.foldl_toList] at hit
  obtain bad | ⟨op,y,n,mem,pair⟩ := collected hit
  · simp at bad
  obtain ⟨pc,found⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨pc,y,n,op,by simpa using found,pair⟩

theorem local_loan {i : Nat} (hit : i ∈ (plan callee quiet d code).locals) :
    let slots := (plan callee quiet d code).slots
    d.args.length ≤ i ∧ i < slots.size ∧ slots[i]!.ty.isLoan := by
  let slots := (plan callee quiet d code).slots
  change i ∈ localLoans d slots at hit
  obtain ⟨⟨s,j⟩,member,eq⟩ := List.mem_filterMap.mp hit
  dsimp only at eq
  split at eq <;> try contradiction
  rename_i valid
  cases Option.some.inj eq
  have found : slots[i]? = some s := by simpa using List.mem_zipIdx_iff_getElem?.mp member
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1)
  exact ⟨of_decide_eq_true ok.1,(Array.getElem?_eq_some_iff.mp found).1,by
    change slots[i]!.ty.isLoan
    simpa [getElem!_def,found] using ok.2⟩

theorem end_operands {g : Env} {ids : List Nat}
    (valid : ∀ i ∈ ids, g.caller.args.length ≤ i ∧ i < g.slots.size ∧ (g.ty i).isLoan) :
    HasOperands g (.endLoans ids) := by
  have shape : Shape g (.endLoans ids) := fun i h => ⟨(valid i h).1,(valid i h).2.2⟩
  refine ⟨shape,?_,?_⟩
  all_goals simp only [Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,Traversal.slots_run]
  all_goals simp only [bind,pure,Id.run,List.append_nil]
  · rintro _ mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact (valid i (List.mem_reverse.mp hi)).2.1
  simp

theorem return_operands {g : Env} (loan : op.lend? = some (v,root)) (has : HasOperands g op) :
    HasOperands g (restore v root (g.ty root) (g.ty v)) := by
  unfold Operation.lend? at loan
  split at loan <;> try contradiction
  all_goals cases Option.some.inj loan
  · have kind : ¬((g.ty root).referent matches .array ..) := by
      have typed : (g.ty root).lendsOctets (g.ty v) := has.1
      unfold Ty.lendsOctets at typed
      split at typed <;> try contradiction
      all_goals rename_i src _; rw [src]; decide
    have release : restore v root (g.ty root) (g.ty v) = .returnOctets v root (g.ty v == .mutbytes) := by
      unfold restore
      cases e : (g.ty root).referent <;> first | rfl | simp [e] at kind
    rw [release]
    refine ⟨⟨has.1,beq_iff_eq⟩,?_,?_⟩
    all_goals have bounds := has.2.1
    all_goals cases (g.ty v == .mutbytes) <;> simp [Traversal.operands_eq,Operation.traverse,StateT.run_bind,
      StateT.run_pure,Traversal.recordSlot_run] at bounds ⊢ <;> exact bounds
  · rw [restore, (Ty.arrayLoan_spec has.1).1]
    refine ⟨⟨has.1,rfl⟩,?_,?_⟩
    all_goals have bounds := has.2.1
    all_goals cases (g.ty v).isExclusiveView <;> simp [Traversal.operands_eq,Operation.traverse,StateT.run_bind,
      StateT.run_pure,Traversal.recordSlot_run] at bounds ⊢ <;> exact bounds

end Vive.Core.Check.LoanLiveness
