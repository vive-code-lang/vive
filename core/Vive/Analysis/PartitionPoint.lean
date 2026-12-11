-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Analysis

/-- Find the boundary between a true prefix and the remaining entries.
    The interval is half open, so the result can equal the array size. -/
@[inline] def partitionPoint (xs : Array α) (before : α → Bool) : Nat :=
  search 0 xs.size (by omega)
where
  @[specialize] search (lo hi : Nat) (bounded : hi ≤ xs.size) : Nat :=
    if active : lo < hi then
      let mid := (lo+hi)/2
      if before xs[mid] then search (mid+1) hi bounded else search lo mid (by omega)
    else lo
    termination_by hi-lo
    decreasing_by all_goals omega

/-- For any split into a true prefix and a false suffix the search
    returns that split, including empty prefixes and suffixes. -/
theorem partitionPoint_eq {xs : Array α} {before : α → Bool} {cut : Nat} (fits : cut ≤ xs.size)
    (splitAt : ∀ i (h : i < xs.size), before xs[i] ↔ i < cut) : partitionPoint xs before = cut := by
  exact within 0 xs.size (Nat.le_refl _) (Nat.zero_le _) fits
where
  within (lo hi : Nat) (bounded : hi ≤ xs.size) (lower : lo ≤ cut) (upper : cut ≤ hi) :
      partitionPoint.search xs before lo hi bounded = cut := by
    rw [partitionPoint.search]
    split
    · rename_i active
      dsimp only
      split
      · rename_i below
        exact within _ _ bounded ((splitAt _ _).mp below) upper
      · rename_i above
        exact within _ _ _ lower (Nat.le_of_not_gt (mt (splitAt _ _).mpr above))
    · omega
    termination_by hi-lo
    decreasing_by all_goals omega

end Vive.Analysis
