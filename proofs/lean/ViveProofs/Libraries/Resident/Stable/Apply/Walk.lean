-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Stage
import ViveProofs.Libraries.Resident.Stable.Apply.Turn

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

variable {p : Checked} {q : CheckedProc} (c : Certificate p q) {w : Window} {id_ : Nat}
  {pol : RunPolicy} {m : Memory} {goal : Sequence Value}

include c

theorem walk (stage : Stage) (first : Nat) (ys : Storage) (xs : Table) (valid : w.Valid ys)
    (length_ : w.n ≤ xs.size) (h : stage.invariant w goal ys xs first) :
    Done p pol m (stage.cost w.n first xs) (stage.frame q w ys id_ xs first) w goal ys id_ xs := by
  cases eq : stage with
  | outer cur last =>
    rw [eq] at h
    obtain ⟨order,fixed,le⟩ := h
    by_cases stop : first = w.n
    · subst first
      refine ⟨ys,xs,?_,Outcome.finish valid order fixed⟩
      exact (finish c).extend (by simp [Stage.cost])
    · have low : first < w.n := by omega
      let next := Stage.inner first last
      have bound : next.cost w.n first xs + 2 ≤ (Stage.outer cur last).cost w.n first xs := by
        simp only [Stage.cost,next]
        omega
      have rest := walk next first ys xs valid length_ (Cycle.start order low fixed)
      exact Reach.done (begin_ c low) bound rest
  | inner i last =>
    rw [eq] at h
    change Cycle goal w.n first i (index xs) (w.read ys) at h
    have inside := Nat.lt_of_lt_of_le h.active length_
    have fit := Nat.lt_trans h.active w.sized
    let nextMap := normalize xs i
    have updated : index nextMap = reset (index xs) i := reset_index inside fit
    have size : w.n ≤ nextMap.size := by simpa [nextMap] using length_
    by_cases closing : index xs i = first
    · let next := Stage.outer (reg i) (reg (index xs i))
      have bound : next.cost w.n (first+1) nextMap + 5 ≤ (Stage.inner i last).cost w.n first xs := by
        simp only [Stage.cost,next,updated]
        have := Remaining.bounded (src := index xs) h.active
        omega
      have good : next.invariant w goal ys nextMap (first+1) := by
        simp only [Stage.invariant,next,updated]
        exact ⟨(h.close closing).1,(h.close closing).2,h.first_⟩
      have rest := walk next (first+1) ys nextMap valid size good
      exact Reach.moved (close c inside fit closing) bound rest h.active .same
    · obtain ⟨zs,valid',order,trace⟩ := turn (id_ := id_) (last := last) (pol := pol) (m := m) c valid length_
          h.active h.next_bound h.first_ closing
      let next := Stage.inner (index xs i) (reg (index xs i))
      have bound : next.cost w.n first nextMap + 12 ≤ (Stage.inner i last).cost w.n first xs := by
        simp only [Stage.cost,next,updated]
        have := Remaining.decrease h.active (h.changes closing)
        omega
      have good : next.invariant w goal zs nextMap first := by
        simp only [Stage.invariant,next,updated,order]
        exact h.advance closing
      have rest := walk next first zs nextMap valid' size good
      exact Reach.moved trace bound rest h.active (by rw [order]; exact .next h.active h.next_bound .same)
termination_by stage.cost w.n first xs
decreasing_by
  all_goals rw [eq]; dsimp only [next] at bound; try dsimp only [nextMap] at bound
  all_goals omega

/-- Every valid plan is applied within 4 + 19n Reference instructions.
    The plan becomes identity and the complete residents have the requested order. -/
theorem worker (ys : Storage) (xs : Table) (valid : w.Valid ys) (size : w.n ≤ xs.size)
    (plan : Plan w.n (index xs)) : Done p pol m (4 + 19*w.n) (Machine.frame q (args w ys id_ xs))
      w (w.read ys ∘ index xs) ys id_ xs := by
  let stage := Stage.outer none none
  have run_ := walk c (pol := pol) (m := m) (id_ := id_) stage 0 ys xs valid size
    ⟨plan.start _,by intro _ low; omega,Nat.zero_le _⟩
  refine Reach.done (enter c) ?_ run_
  simp only [Stage.cost,stage,Nat.sub_zero]
  have := Remaining.limit (index xs) w.n
  omega

end Apply

end ViveProofs.Libraries.Resident.Stable
