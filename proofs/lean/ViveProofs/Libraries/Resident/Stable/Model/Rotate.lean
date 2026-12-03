-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Reflect

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

def boundary (lo mid hi : Nat) := lo+(hi-mid)

/-- Rotation exchanges two adjacent ranges and preserves their internal order. -/
def rotate (lo mid hi i : Nat) :=
  if i < lo ∨ hi ≤ i then i else if i < boundary lo mid hi then i+(mid-lo) else i-(hi-mid)

/-- Every resident crossing the split belongs strictly before those it passes. -/
def Crossed (ord : Order α) (xs : Sequence α) (lo mid hi : Nat) :=
  ∀ x, Within lo mid x → ∀ y, Within mid hi y → ord.le (xs y) (xs x) ∧ ¬ord.le (xs x) (xs y)

namespace Rotate

variable {lo mid hi : Nat} (l : lo ≤ mid) (r : mid ≤ hi)

theorem outside (h : ¬Within lo hi i) : rotate lo mid hi i = i := if_pos (by unfold Within at h; omega)

include l r

theorem first (h : Within lo (boundary lo mid hi) i) :
    rotate lo mid hi i = i+(mid-lo) ∧ Within mid hi (rotate lo mid hi i) := by
  unfold Within boundary at h
  simp only [Within,rotate,boundary]
  repeat' first | omega | split

theorem second (h : Within (boundary lo mid hi) hi i) :
    rotate lo mid hi i = i-(hi-mid) ∧ Within lo mid (rotate lo mid hi i) := by
  unfold Within boundary at h
  simp only [Within,rotate,boundary]
  repeat' first | omega | split

theorem inside (h : Within lo hi i) : Within lo hi (rotate lo mid hi i) := by
  unfold Within at h
  simp only [Within,rotate,boundary]
  repeat' first | omega | split

theorem distinct (e : rotate lo mid hi i = rotate lo mid hi j) : i = j := by
  unfold rotate boundary at e
  repeat' first | omega | split at e

theorem triple : reflect lo mid ∘ reflect mid hi ∘ reflect lo hi = rotate lo mid hi := by
  funext i
  change reflect lo mid (reflect mid hi (reflect lo hi i)) = rotate lo mid hi i
  simp only [reflect,rotate,boundary]
  repeat' first | omega | split

theorem empty (one : mid = lo ∨ mid = hi) : rotate lo mid hi = id := by
  funext i
  simp only [rotate,boundary,id_eq]
  repeat' first | omega | split

omit l r in
theorem swap_one (one : mid = lo+1) (two : hi = mid+1) : rotate lo mid hi = exchange lo mid := by
  funext i
  simp only [rotate,boundary,exchange]
  repeat' first | omega | split

theorem inversion (up : i < j) (down : rotate lo mid hi j ≤ rotate lo mid hi i) :
    Within mid hi (rotate lo mid hi i) ∧ Within lo mid (rotate lo mid hi j) := by
  have h : Within lo (boundary lo mid hi) i ∧ Within (boundary lo mid hi) hi j := by
    unfold rotate boundary at down
    unfold Within boundary
    repeat' first | omega | split at down
  exact ⟨(first l r h.1).2,(second l r h.2).2⟩

theorem motion (cross : Crossed ord xs lo mid hi) (same : ys = xs ∘ rotate lo mid hi)
    (e : Edits lo hi xs ys) : Motion ord lo hi xs ys := by
  refine ⟨e,rotate lo mid hi,fun _ h => inside l r h,fun _ h => outside h,
    fun _ _ eq => distinct l r eq,fun i => congrFun same i,?_⟩
  intro i j lt _ rev
  by_cases asc : rotate lo mid hi i < rotate lo mid hi j
  · exact asc
  · obtain ⟨b,a⟩ := inversion l r lt (show rotate lo mid hi j ≤ rotate lo mid hi i by omega)
    rw [same] at rev
    exact ((cross _ a _ b).2 rev).elim

end Rotate

end ViveProofs.Libraries.Resident.Stable
