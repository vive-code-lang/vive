-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Traversal
import Vive.Core.Check.Flow.Variadic

/-! All authority-bearing inputs of a successful source transfer are occupied. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core
open Vive.Core.Typing Check.Flow.AccessFacts

def Requested : IR.Role → Prop
  | .read | .update | .address | .take => True
  | _ => False

def Needs (f : Frame) (op : Vive.Core.Op) :=
  (∀ p ∈ (operands op).1, Requested p.1 → Present f p.2 true) ∧ ∀ i ∈ (operands op).2, Present f i true

theorem queried (h : Queries c f op) : Needs f op := by
  obtain ⟨w,s⟩ := h.operands
  refine ⟨?_,w⟩
  rintro ⟨role,i⟩ mem yes
  have got := s _ mem
  cases role <;> first | contradiction | exact got | exact got.1

theorem packed (ok : Check.transfer c pc (SlotState.hasLoan f) f (.pack dst fields) = .ok out) : Needs f (.pack dst fields) := by
  by_cases ordinary : Check.partition c.slot dst fields = false
  · exact queried (grouped_unpartitioned rfl ordinary ok)
  have yes : Check.partition c.slot dst fields := by simpa using ordinary
  simp only [Check.transfer,yes,if_true,pure_bind] at ok
  obtain ⟨_,do_,_⟩ := Result.bind_ok ok
  have all : ∀ i ∈ fields, Present f i true := by
    split at do_ <;> try simp only [pure_bind] at do_
    all_goals
      obtain ⟨_,tested,_⟩ := Result.bind_ok do_
      first | exact fun i h => required (Result.forM_ok_iff.mp tested i h) | skip
    obtain ⟨_,_,more⟩ := Result.bind_ok do_
    obtain ⟨_,tested,_⟩ := Result.bind_ok more
    exact fun i h => required (Result.forM_ok_iff.mp tested i h)
  simp only [Needs,Traversal.packing,List.forall_mem_append,List.forall_mem_map,List.forall_mem_cons,Requested]
  simpa using all

theorem opened (ok : Check.transfer c pc (SlotState.hasLoan f) f (.unpack src fields) = .ok out) : Needs f (.unpack src fields) := by
  by_cases ordinary : Check.partition c.slot src fields = false
  · exact queried (grouped_unpartitioned rfl ordinary ok)
  have yes : Check.partition c.slot src fields := by simpa using ordinary
  simp only [Check.transfer,yes,if_true,pure_bind] at ok
  obtain ⟨_,do_,_⟩ := Result.bind_ok ok
  obtain ⟨_,tested,_⟩ := Result.bind_ok do_
  simp only [Needs,Traversal.unpacking,List.forall_mem_append,List.forall_mem_map,List.forall_mem_cons,Requested]
  simpa using required (Check.readOpening_source tested)

private theorem register {w : Arg} (ok : Check.Flow.AccessFacts.Word f w) :
    ∀ i ∈ Traversal.registers w, Present f i true := by cases w <;> simp_all [Traversal.registers,Check.Flow.AccessFacts.Word]

private theorem checkedSpecial (special : ¬simple op)
    (ok : Check.transfer c pc (SlotState.hasLoan f) f op = .ok out) : Needs f op := by
  cases op
  case' object x | bank x => cases x
  all_goals try exact (special rfl).elim
  case fromWords | caseOf | inject => exact queried (grouped_unpartitioned rfl trivial ok)
  case call => exact queried (call ok)
  case pack => exact packed ok
  case unpack => exact opened ok
  case returnOctets v i edit | object.restore i v _ _ edit =>
    simp only [Check.transfer] at ok
    split at ok <;> try contradiction
    rename_i match_
    simp only [pure_bind] at ok
    obtain ⟨_,test,_⟩ := Result.bind_ok ok
    have view : Present f v true := by rw [Present,eq_of_beq match_]; rfl
    have input : Present f i true := required test
    cases edit <;> simp [Needs,Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,
      Traversal.recordSlot_run,Requested,view,input]
  all_goals
    simp [Needs,Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,
      Traversal.recordSlot_run,Traversal.recordArg_run,Traversal.slots_run,Requested,List.forall_mem_append]
  all_goals
    simp only [Check.transfer] at ok
    obtain ⟨_,action,_⟩ := Result.bind_ok ok
    obtain ⟨_,tested,rest⟩ := Result.bind_ok action
  case reverseRange =>
    obtain ⟨_,_,more⟩ := Result.bind_ok rest
    obtain ⟨_,x,more⟩ := Result.bind_ok more
    obtain ⟨_,y,_⟩ := Result.bind_ok more
    exact ⟨required tested,fun i h => h.elim (register (word y) i) (register (word x) i)⟩
  all_goals
    obtain ⟨_,present_,_⟩ := Result.bind_ok tested
    first | exact required present_ | skip
  obtain ⟨_,index_,_⟩ := Result.bind_ok rest
  exact ⟨required present_,register (word index_)⟩

theorem checked (ok : Check.transfer c pc (SlotState.hasLoan f) f op = .ok out) : Needs f op := by
  by_cases regular : simple op
  · have good := Check.Flow.AccessFacts.primitive (pc:=pc) (c:=c) (s:=f) regular
    unfold Result.Ensures at good
    exact queried (good _ ok)
  · exact checkedSpecial regular ok

end ViveProofs.Optimization.Naming.Availability
