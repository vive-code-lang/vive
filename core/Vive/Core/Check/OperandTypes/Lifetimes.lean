-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LoanLiveness
import Vive.Core.Typing.Traversal
import Std.Data.HashMap.Lemmas

/-! A lifetime plan ends local loans. Every octet parent named
    by the plan comes from a lend in its input code. -/
namespace Vive.Core.Check.LoanLiveness
open Typing

private def collect (loans : Std.HashMap Nat Nat) (ins : Instr) :=
  if let IR.Instruction.step (Operation.lendOctets dst src) _ _ := ins then loans.insert dst src else loans

private theorem collected {prior : Std.HashMap Nat Nat} {xs : List Instr} {v parent : Nat}
    (hit : (xs.foldl collect prior)[v]? = some parent) :
    prior[v]? = some parent ∨ ∃ y n, .step (.lendOctets v parent) y n ∈ xs := by
  induction xs generalizing prior with
  | nil => exact .inl hit
  | cons ins tail ih =>
    obtain old | ⟨y,n,found⟩ := ih hit
    · unfold collect at old
      split at old
      · rw [Std.HashMap.getElem?_insert] at old
        split at old
        · rename_i same
          cases eq_of_beq same
          cases Option.some.inj old
          exact .inr ⟨_,_,.head _⟩
        exact .inl old
      exact .inl old
    exact .inr ⟨y,n,.tail _ found⟩

theorem lender {v parent : Nat} (hit : (plan callee quiet d code).octets[v]? = some parent) :
    ∃ (pc y n : Nat), code[pc]? = some (.step (.lendOctets v parent) y n) := by
  change (code.foldl collect {})[v]? = some parent at hit
  rw [←Array.foldl_toList] at hit
  obtain bad | ⟨y,n,mem⟩ := collected hit
  · simp at bad
  obtain ⟨pc,found⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨pc,y,n,by simpa using found⟩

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

theorem return_operands {g : Env} (has : HasOperands g (.lendOctets v root)) :
    HasOperands g (.returnOctets v root (g.ty v == .mutbytes)) := by
  refine ⟨⟨has.1,beq_iff_eq⟩,?_,?_⟩
  all_goals have bounds := has.2.1
  all_goals cases (g.ty v == .mutbytes) <;> simp [Traversal.operands_eq,Operation.traverse,StateT.run_bind,
    StateT.run_pure,Traversal.recordSlot_run] at bounds ⊢ <;> exact bounds

end Vive.Core.Check.LoanLiveness
