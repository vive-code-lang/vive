-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Versions.Plan
import Vive.Core.Optimize.Elision.Walk

namespace Vive.Core.Optimizer
open Reference Elision Vive.Analysis

/-- Interpret the actual operands of the owner-version gate. -/
def Guard.passes (s : Slots) : Guard → Prop
  | .entry g => ∃ i n, readArg s (.reg g.index) = .ok i ∧ readArg s g.limit = .ok n ∧
      g.passes i n (Loops.Incoming.length s g.owner)
  | .iteration g => ∃ i n, readArg s (.reg g.index) = .ok i ∧ readArg s g.limit = .ok n ∧
      g.passes i n (Loops.Incoming.length s)

theorem Guard.passed (h : Guard.passes s gate) : gate.conditions.Holds s := by
  cases gate with
  | entry g =>
    obtain ⟨i,n,idx,lim,pass⟩ := h
    have order := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1)
    have room := of_decide_eq_true (Bool.and_eq_true_iff.mp pass).2
    have length := length_le s g.owner
    intro f member
    simp only [conditions,List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl|rfl|rfl <;>
      simp only [Rule.order,Form.within,Form.eval_plus,Form.eval_literal,Form.eval_term,operand lim,operand idx,values] <;> omega
  | iteration g =>
    obtain ⟨i,n,idx,lim,pass⟩ := h
    obtain ⟨lt,all⟩ := Bool.and_eq_true_iff.mp pass
    intro f member
    rcases List.mem_cons.mp member with rfl|owner
    · have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true lt)
      simp only [Rule.order,Form.eval_plus,Form.eval_literal,operand lim,operand idx]
      omega
    · obtain ⟨v,selected,rfl⟩ := List.mem_map.mp owner
      have := of_decide_eq_true (List.all_eq_true.mp all v selected)
      have length := length_le s v
      simp only [Form.within,Form.eval_plus,Form.eval_term,Form.eval_literal,operand idx,values]
      omega

/-- Entering a version at a comparison successor takes a real source
    edge with no writes. An equality-version gate starts at the header. -/
theorem Admission.enter (code : Admission p head first gate) (passed : Guard.passes s gate) :
    head = first ∨ RawStep p policy head s first s := by
  cases code with
  | entry _ _ _ _ h => exact .inl h.symm
  | iteration g cmp rev yes no atPC edge =>
    obtain ⟨i,n,idx,lim,pass⟩ := passed
    let arm := LoopVersion.prefixArm cmp rev
    let args := LoopVersion.ordered rev (.reg g.index) g.limit
    have lt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1)
    have ne : i ≠ n := fun h => Nat.ne_of_lt lt (congrArg UInt64.toNat h)
    have raw : runOp policy s {} (.cmp cmp args.1 args.2) = .ok ⟨arm,s,{}⟩ := by
      cases rev <;> cases cmp <;>
        simp [args,arm,LoopVersion.ordered,LoopVersion.prefixArm,runOp,idx,lim,bind,pure,Except.bind,Except.pure,
          IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,ne,Ne.symm ne] <;> omega
    rw [← edge]
    exact .inr (.op atPC raw)

theorem Version.unchecked_sound (v : Version p) (gate : Guard.passes entry v.guard)
    (shape : p.decl.slots.length ≤ entry.size)
    (path : (v.guard.scope v.region).Path p policy entry pc s) (used : v.unchecked pc)
    (code : p.code[pc]?.bind Access.atInstr = some a)
    (index : readArg s a.index = .ok i) (size : extent s a.owner = n) : i.toNat + a.width ≤ n :=
  v.sites.guarded (Guard.passed gate) shape path used code index size

end Vive.Core.Optimizer
