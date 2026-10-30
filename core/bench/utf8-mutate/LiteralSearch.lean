import Std

/-- A reverse-oriented candidate reports the first byte in the forward view.
    Every compared byte is inside its original haystack and needle. -/
theorem reverse_literal_window (size needle pos i : Nat) (fits : pos + needle ≤ size)
    (inside : i < needle) :
    size - 1 - (pos + i) = (size - needle - pos) + (needle - 1 - i) ∧
      size - needle - pos + needle ≤ size := by omega

/-- A match must place each pattern byte at or after the first haystack
    occurrence of that byte. Clamping this lower bound cannot skip a match. -/
theorem first_byte_lower_bound (candidate offset earliest : Nat)
    (occurs : earliest ≤ candidate + offset) : earliest - offset ≤ candidate := by omega

/-- The first required pair and the previously known lower bound can both
    exclude earlier starts. Neither excludes an actual occurrence. -/
theorem required_pair_lower_bound (candidate offset earliest lower : Nat)
    (occurs : earliest ≤ candidate + offset) (prior : lower ≤ candidate) :
    max lower (earliest - offset) ≤ candidate := by omega

/-- Skipping an unmatched leading anchor and seeking the partner byte leave
    every possible pair available to the packed lane search. -/
theorem pair_after_failed_anchor (anchor partner candidate : Nat)
    (failed : anchor < candidate) (needed : partner ≤ candidate + 1) :
    max (anchor + 1) (partner - 1) ≤ candidate := by omega

/-- Reverse search numbers a pair from its right edge. Its natural start
    still lies fully inside the window. -/
theorem reverse_adjacent_pair (size start : Nat) (inside : start + 2 ≤ size) :
    size - 1 - (start + 1) = size - 2 - start ∧
      size - 2 - (size - 2 - start) = start := by omega

/-- A right-half mismatch advances to a larger position within the word-sized
    haystack even if the old candidate was the last one that could fit. -/
theorem critical_mismatch_step (pos size needle cut i : Nat)
    (fits : pos + needle ≤ size) (right : cut ≤ i) (inside : i < needle) :
    pos < pos + (i - cut + 1) ∧ pos + (i - cut + 1) ≤ size := by omega

/-- A nontrivial long-period factor advances at most one complete needle. -/
theorem long_period_step (needle cut : Nat) (positive : 0 < cut) (inside : cut < needle) :
    0 < max cut (needle - cut) + 1 ∧ max cut (needle - cut) + 1 ≤ needle := by omega

/-- Computing a new maximal-suffix candidate cannot cross the pattern end. -/
theorem suffix_factor_step (right offset n : Nat) (fits : right + offset < n) :
    right < right + (offset + 1) ∧ right + (offset + 1) ≤ n := by omega
