-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.BufferOps
import ViveProofs.CoreSyntax.StorageOp.Buffer.Resolution

/-! Bulk transfers require duplication of each copied element.
    Overwriting an existing range also requires forgetting its
    prior values. The requirements are checked in the program's
    record environment at the element type of the destination. -/
namespace ViveProofs.CoreSyntax.StorageOp.Buffer
open Vive.Core
open Check (OperandScope bufferElem)
open Requirements (bulkUses Property)
open Header (bind_iff)

def Permitted (records : List Record) (scope : OperandScope) (i : Nat) (uses : List Property) :=
  ∃ elem, (scope.slot i).ty = .buf elem ∧ ∀ use_ ∈ uses, use_.check records elem = .ok ()

def Bulk (records : List Record) (scope : OperandScope) : Op → Prop
  | .copyWithin dst .. | .copyFromSlice dst .. => Permitted records scope dst [.duplicate,.forget]
  | .extendWithin dst .. | .appendSlice dst .. => Permitted records scope dst [.duplicate]
  | _ => True

private theorem all_iff (xs : List α) (f : α → Result Unit) : xs.forM f = .ok () ↔ ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp [pure,Except.pure]
  | cons x xs ih =>
    change forM (x::xs) f = .ok () ↔ _
    change forM xs f = .ok () ↔ _ at ih
    rw [List.forM_cons]
    cases e : f x <;> simp [e,bind,Except.bind,ih]

private theorem unique (p : Unit → Prop) : (∃ x, p x) ↔ p () := ⟨fun ⟨_,h⟩ => h,fun h => ⟨_,h⟩⟩

theorem bulk_iff (r : List Record) (s : OperandScope) (input : Op) :
    (do
      if let some (dst,properties) := bulkUses input then
        let elem ← bufferElem s dst
        properties.forM (fun k => k.check r elem)
      return input) = .ok result ↔ Bulk r s input ∧ input = result := by
  have needs (u : Op) : Bulk r s u ↔ (match bulkUses u with | none => True | some (i,ks) => Permitted r s i ks) := by
    cases u <;> rfl
  rw [needs]
  rcases bulkUses input with _ | ⟨dst,uses⟩
  all_goals simp only [bind_iff,elem_iff,Permitted,pure,Except.pure,Except.ok.injEq,exists_and_right,true_and]
  all_goals simp only [unique,all_iff,←and_assoc,exists_and_right]

end ViveProofs.CoreSyntax.StorageOp.Buffer
