-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Model.Selection

namespace ViveProofs.Libraries.Resident

open IndexedSort

namespace Gather

def width (i hi : Nat) := min (hi-i) 5

/-- The prefix takes the upper median of each consecutive group of
    five, including the last short group. A refusal while sorting
    a group preserves its residents. -/
inductive Groups (ord : Order α) (hi : Nat) : Nat → Nat → Sequence α → Option Nat → Sequence α → Prop
  | done : Groups ord hi hi dst xs (some dst) xs
  | failed (low : i < hi) (edit : Edits i (i+width i hi) xs ys) : Groups ord hi i dst xs none ys
  | next (low : i < hi) (ordered : ResultRange ord i (i+width i hi) xs true ys)
      (more : Groups ord hi (i+width i hi) (dst+1) (swap ys dst (i+width i hi/2)) stop zs) :
      Groups ord hi i dst xs stop zs

namespace Groups

theorem edits (run_ : Groups ord hi i dst xs bound ys) (fits : dst ≤ i) : Edits dst hi xs ys := by
  induction run_ with
  | done => exact .same
  | failed lt e => exact e.extend fits (by unfold width; omega)
  | @next i xs ys dst bound zs low ordered rest ih =>
    have n : 0 < width i hi ∧ i+width i hi ≤ hi := by unfold width; omega
    refine (ordered.edits.extend fits n.2).trans ((Edits.one (i := dst) (j := i+width i hi/2) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩).trans ?_)
    exact (ih (by omega)).extend (by omega) (by omega)

theorem count (run_ : Groups ord hi i dst xs stop ys) (succeeded : stop = some end_) :
    end_ = dst + (hi-i+4)/5 := by
  induction run_ with
  | done => cases succeeded; omega
  | failed => contradiction
  | next low _ _ ih => have := ih succeeded; unfold width at this; omega

theorem smaller (run_ : Groups ord hi lo lo xs (some end_) ys) (large : 16 < hi-lo) : lo < end_ ∧ end_ < hi := by
  have := run_.count rfl
  omega

end Groups
end Gather

end ViveProofs.Libraries.Resident
