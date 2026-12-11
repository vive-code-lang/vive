-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks

/-!
The position map preserves the ordered set of C objects. All name lookups in a worker resolve to declared storage.
-/

namespace ViveProofs.Renderer.Views

open Vive.C.Views

/-- The C objects in the order in which their declarations appear. -/
def objects (vars : Vars) := vars.filter fun x => !x.name.isEmpty

theorem positioned_objects (read : positioned start skipped xs = some ys) : objects ys = objects xs := by
  induction xs generalizing start skipped ys with
  | nil => cases Option.some.inj read; rfl
  | cons x xs ih =>
    simp only [positioned,Option.bind_eq_bind] at read
    obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
    obtain ⟨i,_,read⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,_,read⟩ := Option.bind_eq_some.mp read
    obtain ⟨zs,rest,eq⟩ := Option.bind_eq_some.mp read
    cases Option.some.inj eq
    have tail := ih rest
    unfold objects at tail ⊢
    simp [List.filter_append,List.filter_cons,vacantHome,tail,show "".isEmpty = true from rfl]

theorem arranged_objects (w : Worker) : objects (arrange w).locals = objects w.locals := by
  unfold arrange
  dsimp only
  split
  · rfl
  · cases seen : positioned w.params.length (omissions w) w.locals with
    | none => rfl
    | some ys => exact positioned_objects seen

theorem proposed_objects (w : Worker) : objects (proposals w).vars = objects w.vars := by
  change objects (w.params ++ (arrange w).locals) = objects (w.params ++ w.locals)
  simp only [objects,List.filter_append]
  exact congrArg _ (arranged_objects w)

theorem named_object (found : namedAt vars i) : ∃ x ∈ objects vars, vars[i]? = some x := by
  cases pos : vars[i]? with
  | none => simp [namedAt,pos] at found
  | some x =>
    have valid : !x.name.isEmpty := by simpa [namedAt,pos] using found
    exact ⟨x,List.mem_filter.mpr ⟨List.mem_of_getElem? pos,valid⟩,rfl⟩

theorem located (hit : index? vars p = some i) (slot : vars[i]? = some x) : x.place = p := by
  rw [index?,Vive.C.Scalar.Place.index?_eq] at hit
  have exact_ := List.of_findIdx?_eq_some (Option.filter_eq_some.mp hit).1
  simpa [slot] using exact_

/-- Storage indexed by a C expression belongs to the original declaration
    row, even when the worker has unallocated divmod destinations. -/
theorem declared_object (w : Worker) (hit : index? (proposals w).vars p = some i) :
    ∃ x ∈ objects w.vars, (proposals w).vars[i]? = some x ∧ x.place = p := by
  rw [←proposed_objects]
  obtain ⟨x,mem,slot⟩ := named_object (named_index hit)
  exact ⟨x,mem,slot,located hit slot⟩

end ViveProofs.Renderer.Views
