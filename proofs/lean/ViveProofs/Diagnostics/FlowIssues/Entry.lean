-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.FlowIssues.Message
import ViveProofs.Diagnostics.Ordered

/-! Initial loan diagnostics identify the declaration and the missing root in its original order. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Check

private theorem roots (d : Proc) (input : LoanOrigin String) :
    (declaredLoan d input).map (·.roots) = input.roots.mapM (slotIndex d) := by
  cases input with
  | exact a path =>
    simp only [declaredLoan,LoanOrigin.mapM,LoanOrigin.roots,List.mapM_cons,List.mapM_nil]
    cases slotIndex d a <;> rfl
  | product a b =>
    simp only [declaredLoan,LoanOrigin.mapM,LoanOrigin.roots,List.mapM_cons,List.mapM_nil]
    cases slotIndex d a <;> cases slotIndex d b <;> rfl
  | alternatives a b tail =>
    simp only [declaredLoan,LoanOrigin.mapM,LoanOrigin.roots,List.mapM_cons]
    cases slotIndex d a <;> cases slotIndex d b <;> cases tail.mapM (slotIndex d) <;> rfl

theorem loan_iff (d : Proc) (origins : LoanOrigin String) :
    declaredLoan d origins = .error reason ↔ ∃ i, FirstError (slotIndex d) origins.roots i reason := by
  rw [←list_error_iff,←roots]
  cases declaredLoan d origins <;> simp [Except.map]

def initialText (d : Proc) (slot : Slot) (reason : String) :=
  s!"{slot.location.getD d.location}: {reason} (initial loan of '{slot.name}' in procedure '{d.sourceName}')"

theorem slot_iff (d : Proc) (slot : Slot) :
    entrySlot d slot = .error msg ↔ slot.live ∧ ∃ origins reason, slot.origins = some origins ∧
      declaredLoan d origins = .error reason ∧ msg = initialText d slot reason := by
  unfold entrySlot
  cases slot.live <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,
    false_and,true_and,pure_bind]
  · simp [pure,Except.pure]
  cases h : slot.origins
  · simp [pure,Except.pure]
  rename_i origins
  cases got : declaredLoan d origins <;>
    simp [got,bind,Except.bind,pure,Except.pure,Except.mapError,initialText,eq_comm]

/-- The first malformed live slot and the first failing lookup
    in its ordered list of declared source names. -/
structure Invalid (d : Proc) (msg : String) where
  index : Nat
  slot : Slot
  origin : LoanOrigin String
  root : Nat
  reason : String
  first : FirstError (entrySlot d) d.slots index msg
  input : d.slots[index]? = some slot
  live : slot.live
  parent : slot.origins = some origin
  bad : FirstError (slotIndex d) origin.roots root reason
  display : msg = initialText d slot reason

theorem Invalid.missing (bad : Invalid d msg) :
    ∃ name, bad.origin.roots[bad.root]? = some name ∧ slotIndex d name = .error bad.reason ∧
      name ∉ d.slots.map (·.name) := by
  obtain ⟨name,hit,failed⟩ := bad.bad.item
  refine ⟨name,hit,failed,fun mem => ?_⟩
  have ok := (slotIndex_iff d name _).mpr ⟨mem,rfl⟩
  rw [failed] at ok
  contradiction

private theorem slots (d : Proc) :
    d.slots.toArray.mapM (entrySlot d) = .error msg ↔ ∃ i, FirstError (entrySlot d) d.slots i msg := by
  rw [List.mapM_toArray,←list_error_iff]
  cases d.slots.mapM (entrySlot d) <;> simp [Functor.map,Except.map]

theorem entry_iff (d : Proc) : d.slots.toArray.mapM (entrySlot d) = .error msg ↔ Nonempty (Invalid d msg) := by
  rw [slots]
  constructor
  · rintro ⟨i,first⟩
    obtain ⟨slot,at_,failed⟩ := first.item
    obtain ⟨live,origins,reason,parent,bad,text⟩ := (slot_iff d slot).mp failed
    obtain ⟨j,err⟩ := (loan_iff ..).mp bad
    exact ⟨⟨i,slot,origins,j,reason,first,at_,live,parent,err,text⟩⟩
  · rintro ⟨bad⟩
    exact ⟨bad.index,bad.first⟩

end ViveProofs.Diagnostics.FlowIssues
