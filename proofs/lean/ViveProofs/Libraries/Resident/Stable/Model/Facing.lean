-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Rotate

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

def Bridges (ord : Order α) (xs : Sequence α) (lo mid hi : Nat) :=
  ∀ i, Within lo mid i → ∀ j, Within mid hi j → ord.le (xs i) (xs j)

structure Facing (ord : Order α) (xs : Sequence α) (lo mid hi : Nat) : Prop where
  lower : lo ≤ mid
  upper : mid ≤ hi
  left : OrderedRange ord lo mid xs
  right : OrderedRange ord mid hi xs

namespace Facing

variable {ord : Order α} {xs : Sequence α} (s : Facing ord xs lo mid hi)

include s

theorem join (bridge : Bridges ord xs lo mid hi) : OrderedRange ord lo hi xs := by
  intro i j a b c
  by_cases first : j < mid
  · exact s.left i j a b first
  by_cases last : mid ≤ i
  · exact s.right i j last b c
  exact bridge i ⟨a,by omega⟩ j ⟨by omega,c⟩

theorem empty (none_ : lo = mid ∨ mid = hi) : OrderedRange ord lo hi xs := by
  apply s.join
  intro i a j b
  unfold Within at a b
  omega

theorem enough (bound : ord.le (xs (mid-1)) (xs mid)) : OrderedRange ord lo hi xs := by
  apply s.join
  intro i a j b
  have := a.2
  exact ord.trans (s.left _ _ a.1 (by omega) (by omega)) (ord.trans bound (s.right _ _ (Nat.le_refl _) b.1 b.2))

theorem cross (end_ : ord.le (xs (hi-1)) (xs lo)) (strict : ¬ord.le (xs lo) (xs (hi-1))) :
    Crossed ord xs lo mid hi := by
  intro x a y b
  have := b.2
  have top := s.right y (hi-1) b.1 (by omega) (by omega)
  have low := s.left lo x (Nat.le_refl _) a.1 a.2
  exact ⟨ord.trans top (ord.trans end_ low),fun r => strict (ord.trans low (ord.trans r top))⟩

theorem crossed (over : Crossed ord xs lo mid hi) : OrderedRange ord lo hi (xs ∘ rotate lo mid hi) := by
  intro i j a b c
  by_cases left : i < boundary lo mid hi
  · obtain ⟨e,l⟩ := Rotate.first s.lower s.upper ⟨a,left⟩
    by_cases same : j < boundary lo mid hi
    · obtain ⟨f,r⟩ := Rotate.first s.lower s.upper (i := j) ⟨by omega,same⟩
      exact s.right _ _ l.1 (by omega) r.2
    · obtain ⟨_,r⟩ := Rotate.second s.lower s.upper (i := j) ⟨by omega,c⟩
      exact (over _ r _ l).1
  · obtain ⟨e,l⟩ := Rotate.second s.lower s.upper (i := i) ⟨by omega,by omega⟩
    obtain ⟨f,r⟩ := Rotate.second s.lower s.upper (i := j) ⟨by omega,c⟩
    exact s.left _ _ l.1 (by omega) r.2

end Facing

theorem Bridges.first (s : Bridges ord xs lo mid hi) (e : Motion ord lo mid xs ys) : Bridges ord ys lo mid hi := by
  intro i a j b
  obtain ⟨k,h,eq⟩ := e.source a
  have same := e.edits.outside (k := j) (by unfold Within at *; omega)
  rw [eq,same]
  exact s k h j b

theorem Bridges.last (s : Bridges ord xs lo mid hi) (e : Motion ord mid hi xs ys) : Bridges ord ys lo mid hi := by
  intro i a j b
  obtain ⟨k,h,eq⟩ := e.source b
  have same := e.edits.outside (k := i) (by unfold Within at *; omega)
  rw [eq,same]
  exact s i a k h

end ViveProofs.Libraries.Resident.Stable
