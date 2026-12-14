-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Apply.Stage

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

/-- The vector worker swaps directly and the slice worker calls a
    nested helper. Both traverse the same destination-to-source cycles. -/
structure Loop (p : Checked) (pol : RunPolicy) (m : Memory) (w : Window) where
  target : Storage → Table → Slots
  frame : Storage → Table → Nat → Stage → Machine.Frame
  fee : Nat
  positive : 0 < fee
  finish : ∀ {ys xs cur last}, Returns p pol 2 (frame ys xs w.n (.outer cur last)) m true (target ys xs) m
  begin_ : ∀ {ys xs first cur last}, first < w.n → Reach p pol m (frame ys xs first (.outer cur last))
    (frame ys xs first (.inner first last)) 2
  close : ∀ {ys xs first i last}, i < xs.size → i < UInt64.size → index xs i = first →
    Reach p pol m (frame ys xs first (.inner i last))
      (frame ys (normalize xs i) (first+1) (.outer (reg i) (reg (index xs i)))) (if i = first then 4 else 5)
  turn : ∀ {zs xs first i last}, w.Valid zs → w.n ≤ xs.size → i < w.n → index xs i < w.n →
    first < w.n → index xs i ≠ first →
    ∃ ys, w.Valid ys ∧ w.read ys = swap (w.read zs) i (index xs i) ∧
      Reach p pol m (frame zs xs first (.inner i last))
        (frame ys (normalize xs i) first (.inner (index xs i) (reg (index xs i)))) fee

variable {p : Checked} {w : Window} {pol : RunPolicy} {m : Memory} (g : Loop p pol m w) {goal : Sequence Value}

theorem Loop.walk (stage : Stage) (first : Nat) (ys : Storage) (xs : Table) (valid : w.Valid ys)
    (length_ : w.n ≤ xs.size) (h : stage.invariant w goal ys xs first) :
    Finished p pol m (stage.cost w.n first xs g.fee) (g.frame ys xs first stage) w goal ys g.target xs := by
  cases eq : stage with
  | outer cur last =>
    rw [eq] at h
    obtain ⟨order,fixed,le⟩ := h
    by_cases stop : first = w.n
    · subst first
      refine ⟨ys,xs,?_,Outcome.finish valid order fixed⟩
      exact g.finish.extend (by simp [Stage.cost])
    · have low : first < w.n := by omega
      let next := Stage.inner first last
      have bound : next.cost w.n first xs g.fee + 2 ≤ (Stage.outer cur last).cost w.n first xs g.fee := by
        simp only [Stage.cost,next]
        omega
      have rest := walk next first ys xs valid length_ (Cycle.start order low fixed)
      exact Reach.done (g.begin_ low) bound rest
  | inner i last =>
    rw [eq] at h
    change Cycle goal w.n first i (index xs) (w.read ys) at h
    have inside := Nat.lt_of_lt_of_le h.active length_
    have fit := Nat.lt_trans h.active w.sized
    let nextMap := normalize xs i
    have updated : index nextMap = reset (index xs) i := reset_index inside fit
    have size : w.n ≤ nextMap.size := by simpa [nextMap] using length_
    have charge := congrArg (g.fee * ·) (Remaining.reset_cost (src := index xs) h.active)
    simp only [Nat.mul_add] at charge
    by_cases closing : index xs i = first
    · let next := Stage.outer (reg i) (reg (index xs i))
      have bound : next.cost w.n (first+1) nextMap g.fee + (if i = first then 4 else 5) ≤ (Stage.inner i last).cost w.n first xs g.fee := by
        simp only [Stage.cost,next,updated]
        rw [closing] at charge
        have := g.positive
        by_cases fixed : first = i <;> simp [fixed,eq_comm (a:=i)] at charge ⊢ <;> omega
      have good : next.invariant w goal ys nextMap (first+1) := by
        simp only [Stage.invariant,next,updated]
        exact ⟨(h.close closing).1,(h.close closing).2,h.first_⟩
      have rest := walk next (first+1) ys nextMap valid size good
      exact Reach.moved (g.close inside fit closing) bound rest h.active .same
    · obtain ⟨zs,valid',order,trace⟩ := g.turn (last := last) valid length_
          h.active h.next_bound h.first_ closing
      let next := Stage.inner (index xs i) (reg (index xs i))
      have bound : next.cost w.n first nextMap g.fee + g.fee ≤ (Stage.inner i last).cost w.n first xs g.fee := by
        simp only [Stage.cost,next,updated]
        rw [if_neg (h.changes closing),Nat.mul_one] at charge
        omega
      have good : next.invariant w goal zs nextMap first := by
        simp only [Stage.invariant,next,updated,order]
        exact h.advance closing
      have rest := walk next first zs nextMap valid' size good
      exact Reach.moved trace bound rest h.active (by rw [order]; exact .next h.active h.next_bound .same)
termination_by stage.cost w.n first xs g.fee
decreasing_by
  all_goals rw [eq]; dsimp only [next] at bound; try dsimp only [nextMap] at bound
  all_goals have := g.positive; first | omega | split at bound <;> omega

theorem Loop.run {charge : Nat} (init : Reach p pol m f (g.frame ys xs 0 (.outer none none)) charge)
    (valid : w.Valid ys) (size : w.n ≤ xs.size) (plan : Plan w.n (index xs)) :
    Finished p pol m (charge + 2 + (6+g.fee)*w.n) f w (w.read ys ∘ index xs) ys g.target xs := by
  let stage := Stage.outer none none
  have run_ := g.walk stage 0 ys xs valid size ⟨plan.start _,by intro _ low; omega,Nat.zero_le _⟩
  refine Reach.done init ?_ run_
  simp only [Stage.cost,stage,Nat.sub_zero,Nat.add_mul]
  have := Nat.mul_le_mul_left g.fee (Remaining.limit (index xs) w.n)
  omega

end Apply

end ViveProofs.Libraries.Resident.Stable
