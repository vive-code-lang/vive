-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Primitive

/-! An instruction’s output and consuming roles address disjoint sets of slots. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing

def Gains (op : Vive.Core.Op) (i : Nat) := (.write,i) ∈ (operands op).1 ∨ (.update,i) ∈ (operands op).1

def Loses (op : Vive.Core.Op) (i : Nat) := (.take,i) ∈ (operands op).1 ∨ (.clear,i) ∈ (operands op).1

def Disjoint (op : Vive.Core.Op) := ∀ i, Gains op i → ¬Loses op i

set_option maxHeartbeats 2500000 in
theorem disjoint (is_ : Primitive op) (types : Shape g op) : Disjoint op := by
  intro i put take
  cases op <;> try contradiction
  case' destination arg | object arg | host arg | protocol arg | bank arg | scalar _ arg => cases arg
  case' caseOf _ _ _ b | returnOctets _ _ b => cases b
  case' openWindow w => obtain ⟨a,b,c,d,s⟩ := w; cases s
  all_goals
    simp [Loses,Traversal.operands_eq,Operation.traverse,ScalarOp.traverse,Option.mapM,StateT.run_bind,StateT.run_pure,
      Traversal.recordSlot_run,Traversal.recordArg_run,Traversal.slots_run,Traversal.args_run] at take
  all_goals
    simp [Gains,Traversal.operands_eq,Operation.traverse,ScalarOp.traverse,Option.mapM,StateT.run_bind,StateT.run_pure,
      Traversal.recordSlot_run,Traversal.recordArg_run,Traversal.slots_run,Traversal.args_run] at put
  case object.restore => split at take <;> simp at take
  all_goals simp [Shape,Destination] at types
  all_goals subst_vars <;> first | contradiction | exact types.1.1 take | exact types.1.1 put | exact types.1 rfl | skip
  case object.openPrefix | object.closePrefix =>
    obtain ⟨_,_,src,dst⟩ := types
    cases src.symm.trans dst
  case cellStorage narrow =>
    obtain ⟨_,_,src,dst⟩ := types
    have same := src.symm.trans dst
    cases narrow <;> contradiction
  all_goals first
    | have eq := congrArg sizeOf types; simp at eq
    | obtain ⟨one,t,_,eq⟩ := types; rw [←eq] at one; contradiction

end ViveProofs.Optimization.Naming.Availability
