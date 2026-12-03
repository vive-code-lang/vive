-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Region

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

def edge (first width n : Nat) := min (first+width) n

namespace Edge

theorem lower (low : first ≤ n) : first ≤ edge first width n := by unfold edge; omega

theorem upper : edge first width n ≤ n := Nat.min_le_right ..

theorem inside (lt : first < n) (pos : 0 < width) : first < edge first width n := by unfold edge; omega

theorem twice : edge (edge first width n) width n = edge first (width+width) n := by unfold edge; omega

theorem offset (le : first ≤ n) : first + min width (n-first) = edge first width n := by unfold edge; omega

end Edge

/-- One pass has sorted each width-sized run stably, including
    a possible shorter final run. -/
inductive Runs (ord : Order Nat) (src : IndexMap) (n width : Nat) : Nat → Prop where
  | done : Runs ord src n width n
  | more (lo : first < n) (run_ : Run ord src first (edge first width n))
    (tail : Runs ord src n width (edge first width n)) : Runs ord src n width first

namespace Runs

theorem step (runs : Runs ord src n width first) : Run ord src first (edge first width n) ∧
    Runs ord src n width (edge first width n) := by
  cases runs with
  | done =>
    rw [show edge n width n = n by unfold edge; omega]
    exact ⟨.empty,.done⟩
  | more _ h tail => exact ⟨h,tail⟩

theorem pair (runs : Runs ord src n width first) (lo : first ≤ n) :
    Pair ord src first (edge first width n) (edge first (width+width) n) ∧
    Runs ord src n width (edge first (width+width) n) := by
  obtain ⟨a,next⟩ := runs.step
  obtain ⟨b,last⟩ := next.step
  rw [← Edge.twice]
  exact ⟨⟨Edge.lower lo,Edge.lower Edge.upper,a,b⟩,last⟩

theorem complete (runs : Runs ord src n width 0) (done : n ≤ width) : Run ord src 0 n := by
  have h := runs.step.1
  simpa [edge,Nat.min_eq_right done] using h

theorem seed (fixed : Fixed src n) (first : Nat) (low : first ≤ n) : Runs ord src n 1 first := by
  by_cases end_ : first = n
  · subst first; exact .done
  have lt : first < n := by omega
  refine .more lt ?_ ?_
  · rw [show edge first 1 n = first+1 by unfold edge; omega]
    exact Run.singleton (fixed _ lt)
  · rw [show edge first 1 n = first+1 by unfold edge; omega]
    exact seed fixed (first+1) lt
termination_by n-first

end Runs

end ViveProofs.Libraries.Resident.Stable
