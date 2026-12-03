-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Passes
import ViveProofs.Libraries.Resident.Stable.Model.Arrange

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

/-- For an in-place pass the sorted positions are already occupied by
    their residents. The map of the current run to itself is identity. -/
abbrev Series (ord : Order α) (xs : Sequence α) := Runs (original ord xs) id

namespace Series

theorem segment (h : OrderedRange ord lo hi xs) : Run (original ord xs) id lo hi :=
  ⟨fun _ p => p,fun _ _ _ _ eq => eq,fun i j x y z => ⟨h i j x y z, fun _ => y⟩⟩

theorem values (h : Run (original ord xs) id lo hi) : OrderedRange ord lo hi xs :=
  fun i j x y z => (h.sorted i j x y z).1

theorem seed : Series ord xs n 1 0 := Runs.seed (fun _ _ => rfl) 0 (Nat.zero_le _)

theorem pair (h : Series ord xs n width k) (mid : k+width < n) :
    Facing ord xs k (k+width) (edge k (width+width) n) ∧ Series ord xs n width (edge k (width+width) n) := by
  obtain ⟨s,t⟩ := Runs.pair h (by omega)
  rw [show edge k width n = k+width by unfold edge; omega] at s
  exact ⟨⟨s.lo,s.hi,values s.left,values s.right⟩,t⟩

theorem other (src : Series ord xs n width first) (update : Edits lo hi xs ys) (low : hi ≤ first) :
    Series ord ys n width first := by
  induction src with
  | done => exact .done
  | more h run_ _ ih =>
    exact .more h (segment ((values run_).other update (.inl low))) (ih (Nat.le_trans low (Edge.lower (Nat.le_of_lt h))))

theorem rest (src : Series ord xs n width k) (low : k ≤ n) (last : n-k ≤ width) : Series ord xs n (width+width) k := by
  by_cases done : k = n
  · subst k; exact .done
  have e : edge k (width+width) n = n := by unfold edge; omega
  have f : edge k width n = n := by unfold edge; omega
  have part := src.step.1
  refine .more (by omega) (by rwa [e,← f]) (by rw [e]; exact .done)

end Series

def PrefixRuns (ord : Order α) (xs : Sequence α) (n width k : Nat) :=
  ∀ ys, Edits k n xs ys → Series ord ys n width k → Series ord ys n width 0

theorem PrefixRuns.start : PrefixRuns ord xs n width 0 := fun _ _ h => h

theorem PrefixRuns.extend (h : PrefixRuns ord xs n width k) (active : k < n)
    (edit : Edits k (edge k width n) xs ys) (sorted : OrderedRange ord k (edge k width n) ys) :
    PrefixRuns ord ys n width (edge k width n) := by
  intro zs extra tail
  apply h zs ((edit.extend (Nat.le_refl _) Edge.upper).trans
    (extra.extend (Edge.lower (Nat.le_of_lt active)) (Nat.le_refl _)))
  exact .more active (Series.segment (sorted.other extra (.inr (Nat.le_refl _)))) tail

end ViveProofs.Libraries.Resident.Stable
