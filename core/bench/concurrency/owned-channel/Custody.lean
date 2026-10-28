-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Parallel
import Vive.Values.Reference.Machine

namespace Vive.Values.Parallel
open Reference

private def write (out : Slots) (frame : Slots) (pair : Nat × Nat) :=
  frame.set! pair.1 out[pair.2]!

private theorem write_comm (l r frame : Slots) (x y : Nat × Nat) (different : x.1 ≠ y.1) :
    write r (write l frame x) y = write l (write r frame y) x := by
  simpa only [write, Array.set!_eq_setIfInBounds] using
    (Array.setIfInBounds_comm (xs := frame) l[x.2]! r[y.2]! different)

private theorem write_fold (l r : Slots) (x : Nat × Nat) (ys : List (Nat × Nat))
    (different : ∀ y ∈ ys, x.1 ≠ y.1) (frame : Slots) :
    ys.foldl (write r) (write l frame x) = write l (ys.foldl (write r) frame) x := by
  induction ys generalizing frame with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [write_comm l r frame x y (different y (by simp))]
    exact ih (fun z hz => different z (by simp [hz])) _

private theorem fold_comm (l r : Slots) (xs ys : List (Nat × Nat))
    (different : ∀ x ∈ xs, ∀ y ∈ ys, x.1 ≠ y.1) (frame : Slots) :
    ys.foldl (write r) (xs.foldl (write l) frame) = xs.foldl (write l) (ys.foldl (write r) frame) := by
  induction xs generalizing frame with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (fun z hz => different z (by simp [hz]))]
    rw [write_fold l r x ys (different x (by simp))]

/-- For any actual worker outputs, including differing success/refusal occupancy, the checked
    partition makes the two ordinary interpreter return writebacks commute on the entire frame. -/
theorem restore_workers_commute (s : Site) (frame left right : Slots) :
    restoreArgs (restoreArgs frame s.left.slots left) s.right.slots right =
      restoreArgs (restoreArgs frame s.right.slots right) s.left.slots left := by
  change s.right.slots.zipIdx.foldl (write right) (s.left.slots.zipIdx.foldl (write left) frame) = _
  apply fold_comm
  have apart := (List.pairwise_append.mp s.separate).2.2
  intro x hx y hy
  exact apart x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))
    y.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hy))

/-- A refused dispatch has not moved a single argument or performed a modeled allocation. -/
theorem refused_dispatch (policy : RunPolicy) (refused : policy.admitParallel = false)
    (frame : Slots) (mem : Memory) :
    runOp policy frame mem .joinStart = .ok ⟨false, frame, mem⟩ := by
  simp [runOp, refused, pure, Except.pure]

end Vive.Values.Parallel
