-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Passage

/-! An ordinary return copies only the addressed parameter objects.
    Changes to unobserved private slots of a terminal worker have
    no effect on its caller. -/
namespace Vive.C.Views.Program

structure PrefixEq (n : Nat) (logical physical : Slots) : Prop where
  size : physical.size = logical.size
  cells : ∀ i < n, physical[i]? = logical[i]?

theorem PrefixEq.restore (h : PrefixEq n left right) (size : rs.length = n) :
    Call.restore caller left rs = Call.restore caller right rs := by
  unfold Call.restore
  congr 1
  funext i
  cases hit : rs.zipIdx.find? (fun (r,_) => r.slot == i.val && r.writes) with
  | none => rfl
  | some key =>
    obtain ⟨route,j⟩ := key
    have seen := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
    have within := size ▸ (List.getElem?_eq_some_iff.mp seen).1
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h.cells _ within]

inductive Delivery (size : Nat) : Next → Next → Prop where
  | same : Delivery size s s
  | returned (agree : PrefixEq size left right) : Delivery size (.stop ok left heap) (.stop ok right heap)

end Vive.C.Views.Program
