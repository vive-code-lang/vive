-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Inputs

/-! Fresh binding clears derived frame metadata before it
    expands the public value and result slots. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core Prepared
open ExclusiveSlices (NoChildren children)

private def clear (d : Proc) : Proc := {d with
  childWindows := [],stagedResults := []
  args := d.args.map fun (s : Slot) => {s with placeHome := none}
  locals := d.locals.map fun (s : Slot) => {s with placeHome := none} }

private theorem slotList (h : Inventory xs) : Inventory (xs.map fun (s : Slot) => {s with placeHome := none}) :=
  List.forall_mem_map.mpr h

private theorem cleaned (h : Ready d) : Ready (clear d) := by
  let names := h.context.slots
  refine ⟨⟨(slotList names.args).append (slotList names.locals),?_,h.context.labels⟩,h.regular,?_,h.scalar⟩
  · intro n k
    exact h.context.bindings n (List.mem_append_left _ (by simpa [clear] using k))
  · simpa [clear,NoChildren,children,List.takeWhile_map,Function.comp_def] using h.flat

theorem expand (h : Ready d) (plain : d.byteMap = none) (ok : Admission.expandInput false d = .ok q) : Ready q := by
  simp only [Admission.expandInput,Bool.false_eq_true,↓reduceIte,plain] at ok
  apply values (cleaned h)
  simpa only [clear,plain] using Check.atSource_ok ok

end ViveProofs.CoreSyntax.StorageOp.Bound
