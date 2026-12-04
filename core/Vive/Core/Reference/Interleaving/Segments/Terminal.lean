-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Clock

/-! A returned scheduler task remains returned at every extension of its priority list. Consequently two returns on the same clock report the same stop, frame banks and world. Every finite priority list is an interval of some clock. -/
namespace Vive.Core.Reference.Interleaving.Segments

variable {d : Hosted.Driver σ} {s v : Scheduler.World × σ}

theorem middle : span clk i (n+(m+1)) = span clk i n ++ clk (i+n) :: span clk (i+n+1) m := by
  rw [span_add,span_more]

def clock (xs : List Nat) : Clock := fun i => xs[i]?.getD i

theorem interval (xs : List Nat) : span (clock xs) 0 xs.length = xs := by
  apply List.ext_getElem
  · simp [span]
  · intro i hi bound
    simp [span,clock,List.getElem?_eq_getElem bound]

theorem idle : Hosted.run d p cfg pol (.returned stop grants banks) s xs admit = .ok (.returned stop grants banks,s) := by
  induction xs with
  | nil => rfl
  | cons t ts ih => exact ih

theorem persists (ret : Hosted.run d p cfg pol t s (span clk i n) admit = .ok (.returned stop grants banks,v)) (le : n ≤ k) :
    Hosted.run d p cfg pol t s (span clk i k) admit = .ok (.returned stop grants banks,v) := by
  rw [show k = n + (k - n) by omega]
  exact adjoining ret idle

theorem same (left_ : Hosted.run d p cfg pol t s (span clk i n) admit = .ok (.returned l a b,v))
    (right_ : Hosted.run d p cfg pol t s (span clk i m) admit = .ok (.returned r g f,u)) :
    (Scheduler.Task.returned l a b,v) = (.returned r g f,u) := by
  have x := persists left_ (Nat.le_max_left n m)
  have y := persists right_ (Nat.le_max_right n m)
  exact Except.ok.inj (x.symm.trans y)

end Vive.Core.Reference.Interleaving.Segments
