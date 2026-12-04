-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Scalar
import Vive.Core.ScalarForwarding

/-! Primitive preservation through scalar production, movement and disposal, or a disjoint write footprint. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

def Untouched (params : Array Slot) (op : Op) : Prop :=
  ∀ entry ∈ params.toList.zipIdx, refined entry.1.ty → ScalarInputs.primitiveKeeps entry.2 op

instance (params op) : Decidable (Untouched params op) := by unfold Untouched; infer_instance

def Produces (params : Array Slot) : Op → Bool
  | .scalar dst expr => ScalarOnly (params[dst]?.getD default).ty expr
  | .move .. | .drop .. | .clear .. | .endLoans .. | .call .. => true
  | _ => false

def Enabled (params : Array Slot) (op : Op) := Produces params op ∨ Untouched params op
instance (params op) : Decidable (Enabled params op) := by unfold Enabled; infer_instance

private theorem Values.untouched (h : Values params s) (allows : Untouched params op)
    (ran : runOp policy s m op = .ok out) : Values params out.slots := by
  intro j formal found v got
  by_cases has : refined formal.ty
  · have pair : (formal,j) ∈ params.toList.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using found)
    rw [CallInventory.value_eq_join,ScalarInputs.primitive_keeps ran (allows _ pair has),←CallInventory.value_eq_join] at got
    exact h j formal found v got
  exact Denotes.plain has

private theorem Values.remove {g : Env} (is : List Nat) (h : Values g.slots s) :
    Values g.slots (is.foldl (fun state i => state.set! i none) s) := by
  induction is generalizing s with
  | nil => exact h
  | cons i _ ih => exact ih (h.clear i)

theorem Values.advance {g : Env} (h : Values g.slots s) (types : HasOperands g op)
    (allows : Enabled g.slots op) (ran : runOp policy s m op = .ok out) : Values g.slots out.slots := by
  rcases allows with supported | kept
  case inr => exact h.untouched kept ran
  unfold Produces at supported
  split at supported
  · obtain ⟨v,result,done⟩ := Result.bind_ok ran
    cases v <;> cases done
    · exact h
    exact h.put (scalar h types supported result)
  · obtain ⟨_,read,done⟩ := Result.bind_ok ran
    cases done
    obtain ⟨⟨_,ty,_⟩,refs,_⟩ := types
    operand_facts at refs
    exact (h.clear _).put (ty.symm ▸ h.get refs.2 (slot_value read))
  · obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    exact h.clear _
  · cases ran; exact h.clear _
  · cases ran; exact h.remove _
  · cases ran
  · contradiction

end ViveProofs.Execution.Domains
