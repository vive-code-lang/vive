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

private theorem valueExpansion (plain : d.byteMap = none) (ok : Admission.expandInput false d = .ok q) :
    ValueInputs.expand (clear d) = .ok q := by
  simp only [Admission.expandInput,Bool.false_eq_true,↓reduceIte,plain] at ok
  simpa only [clear,plain] using Check.atSource_ok ok

theorem expand (h : Ready d) (plain : d.byteMap = none) (ok : Admission.expandInput false d = .ok q) : Ready q :=
  values (cleaned h) (valueExpansion plain ok)

private theorem unstaged (stage : (d.body[0]?).map (·.words) ≠ some ["stage","results"]) :
    StagedResults.expand d = .ok d := by
  unfold StagedResults.expand
  cases eq : d.body[0]? with
  | none => rfl
  | some ln =>
    have no : ln.words ≠ ["stage","results"] := by simpa [eq] using stage
    simp [no,pure,Except.pure]

theorem unexpanded (plain : d.byteMap = none) (empty : d.valueInputs = [])
    (stage : (d.body[0]?).map (·.words) ≠ some ["stage","results"])
    (ok : Admission.expandInput false d = .ok q) : q.body = d.body := by
  have done := valueExpansion plain ok
  have no : (clear d).valueInputs = [] := empty
  rw [ValueInputs.expand,unstaged (d := clear d) stage] at done
  simp [no,bind,Except.bind,pure,Except.pure] at done
  rw [←done]; rfl

end ViveProofs.CoreSyntax.StorageOp.Bound
