-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.State

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (valid : w.Valid w.initial) (cmp : Comparisons g w) (r : Parts w)

open Scratch

abbrev allocated (w : Window) (m : Memory) := grant (grant m w.n) w.n
abbrev Enough (w : Window) (pol : RunPolicy) (m : Memory) := (Path.planned false).possible m pol w.n
abbrev Pairing (w : Window) (m : Memory) := IndexPlan.Matches (fresh m w.n) (fresh (grant m w.n) w.n)

theorem size {a b : Indices} (pair : Pairing w m a b) : w.n ≤ a.size ∧ w.n ≤ b.size :=
  pair.size (by simp) (by simp)

private theorem fromPlan {a : Indices} (order : Run (Merge.ordering w) a.map 0 w.n)
    (result : Apply.Outcome w (w.read w.initial ∘ a.map) w.initial ys a.table zs) : Completed w w.initial ys 0 w.n true := by
  obtain ⟨plan,sorted⟩ := Run.full order
  have done := Ordered.of_indices plan sorted result.order
  have kept := Tracking.of_ordered done fun _ low => result.moves.outside low
  have edit : Edits 0 w.n (w.read w.initial) (w.read ys) := Edits.lift (n := w.n) (lo := 0) result.moves (by intro _ h'; omega)
  exact .yes result.valid ⟨edit,_,kept⟩ (fun i j _ => done.sorted i j)

variable (enough : Enough w pol m) {a b : Indices} (pair : Pairing w m a b)

include g valid enough pair in
theorem install (order : Run (Merge.ordering w) a.map 0 w.n) (s : Bank) :
    PC p pol q 22 (allocated w m) (buffers w r a b s) (result w pol m) := by
  obtain ⟨ys,ts,ran,post⟩ := Apply.worker (pol := pol) (m := retire b (allocated w m)) (id_ := a.id_) g.install
    w.initial a.table valid (size pair).1 (Run.full order).1
  let z : Indices := ⟨a.id_,ts⟩
  have same : a.Same z := ⟨rfl,post.preserved.size⟩
  obtain ⟨rev,after⟩ := retire_two (pair.flip.change (.refl b) same)
  have final_ : Outcome w pol m ys true (retire z (retire b (allocated w m))) :=
    ⟨fromPlan order post,.planned rev,enough,after,by simp⟩
  refine Scratch.drop (g.body.site 22) b rfl ?_
  refine dropSlice (g.body.site 23) w w.initial rfl ?_
  refine At.call g.apply_ (g.body.site 24) (fun t => (t.set 0 (w.root ys)).set 9 z.slot) ran rfl (by exact Nat.le_refl 5)
    (restore_pair (by simp) (by simp) rfl) ?_
  refine Scratch.drop (g.body.site 25) z rfl ?_
  exact done final_ (g.body.site 26) rfl

include g valid enough pair in
theorem aborted (declined : w.mayRefuse) (s : Bank) :
    PC p pol q 38 (allocated w m) (buffers w r a b s) (result w pol m) := by
  obtain ⟨rev,after⟩ := retire_two pair
  have final_ : Outcome w pol m w.initial false (retire b (retire a (allocated w m))) :=
    ⟨.no valid .same declined,.planned rev,enough,after,fun _ => .inr rfl⟩
  refine Scratch.drop (g.body.site 38) a rfl ?_
  refine Scratch.drop (g.body.site 39) b rfl ?_
  refine dropSlice (g.body.site 40) w w.initial rfl ?_
  exact done final_ (g.body.site 41) rfl

end Sorting

end ViveProofs.Libraries.Resident.Stable
