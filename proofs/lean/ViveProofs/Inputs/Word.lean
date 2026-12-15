-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Bodies

/-! A word's rule collects all matching call arguments. A primitive
    must leave the slot outside its write set or establish disjointness. -/
namespace ViveProofs.Inputs.Word
open Vive.Core ScalarInputs

open FormalPlan.Rows (Ready)

private theorem initial (q : CheckedProc) :
    Ready p (ScalarInputs.initial q) i ∧ AddressFree q.code.toList i ↔ Kind.word.initial q i := by
  unfold Ready ScalarInputs.initial inputRows Kind.initial Kind.eligible
  simp only [withAllowedSlots_eq,Array.getElem?_mapIdx,List.getElem?_toArray]
  cases q.decl.args[i]? <;> simp [and_left_comm,and_assoc,and_comm]

theorem permitsWith_iff (ins : Instr) (has : Formal → Bool) :
    permitsWith (formalKeeps d) has i ins ↔ Kind.word.permits d (fun k => has k) i ins := by
  unfold Kind.permits
  split
  · rw [permits_call]; simp
  · rw [permitsWith.eq_2]; assumption
  · rw [permitsWith.eq_3] <;> first | assumption | simp

theorem offers (q : CheckedProc) : Offers (wordRules q) p i ↔ Kind.word.accepts q p i := by
  classical
  have eq := conditions q (fun k => decide (p k)) i
  simp only [permitsWith_iff,decide_eq_true_eq] at eq
  simpa only [Offers,Contains,Kind.accepts,←initial (p := p),AddressFree] using eq

end ViveProofs.Inputs.Word
