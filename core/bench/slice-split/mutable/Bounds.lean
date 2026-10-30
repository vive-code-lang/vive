import Vive.Values.Reference.Operations

namespace Vive.Std.MutablePredicateSplit

/-- The emitted and unread intervals partition the old interval, except for the
    separator when splitting exclusively. A reverse inclusive scan never tests
    the old last element, so its suffix is nonempty when it finds a separator. -/
theorem split_ranges (lo at_ hi : Nat) (back inclusive : Bool)
    (left : lo ≤ at_) (right : at_ < hi)
    (skipLast : back = true → inclusive = true → at_ + 1 < hi) :
    let cut := if inclusive then at_ + 1 else at_
    let emitted := if back then (at_ + 1, hi) else (lo, cut)
    let unread := if back then (lo, cut) else (at_ + 1, hi)
    lo ≤ emitted.1 ∧ emitted.1 ≤ emitted.2 ∧ emitted.2 ≤ hi ∧
    lo ≤ unread.1 ∧ unread.1 ≤ unread.2 ∧ unread.2 ≤ hi ∧
    (if back then unread.2 ≤ emitted.1 else emitted.2 ≤ unread.1) ∧
    (emitted.2 - emitted.1) + (unread.2 - unread.1) +
      (if inclusive then 0 else 1) = hi - lo ∧
    unread.2 - unread.1 < hi - lo := by
  cases back <;> cases inclusive <;> simp_all <;> omega

end Vive.Std.MutablePredicateSplit

namespace Vive.Std.MutableAdjacentGroups

/-- A yielded nonempty group shares one boundary with the unread range.
    Both remain inside the original child, including when visiting from the back. -/
theorem group_ranges (lo hi count : Nat) (back : Bool)
    (positive : 0 < count) (fits : lo + count ≤ hi) :
    let cut := if back then hi - count else lo + count
    let emitted := if back then (cut, hi) else (lo, cut)
    let unread := if back then (lo, cut) else (cut, hi)
    lo ≤ emitted.1 ∧ emitted.1 < emitted.2 ∧ emitted.2 ≤ hi ∧
    lo ≤ unread.1 ∧ unread.1 ≤ unread.2 ∧ unread.2 ≤ hi ∧
    (if back then unread.2 = emitted.1 else emitted.2 = unread.1) ∧
    emitted.2 - emitted.1 = count ∧
    unread.2 - unread.1 + count = hi - lo ∧ unread.2 - unread.1 < hi - lo := by
  cases back <;> simp <;> omega

end Vive.Std.MutableAdjacentGroups

namespace Vive.Std.MutableSliceTakes

/-- One-sided splitting partitions the remaining interval even when the taken
    side is empty. An inclusive endpoint is converted before applying this cut. -/
theorem take_partition (lo hi index : Nat) (suffix : Bool) (fits : lo + index ≤ hi) :
    let cut := lo + index
    let taken := if suffix then (cut, hi) else (lo, cut)
    let rest := if suffix then (lo, cut) else (cut, hi)
    lo ≤ taken.1 ∧ taken.1 ≤ taken.2 ∧ taken.2 ≤ hi ∧
    lo ≤ rest.1 ∧ rest.1 ≤ rest.2 ∧ rest.2 ≤ hi ∧
    (if suffix then rest.2 = taken.1 else taken.2 = rest.1) ∧
    (taken.2 - taken.1) + (rest.2 - rest.1) = hi - lo := by
  cases suffix <;> simp <;> omega

theorem inclusive_index_fits (lo hi at_ : Nat) (valid : at_ < hi - lo)
    (word : hi < 2^64) : at_ + 1 < 2^64 ∧ lo + (at_ + 1) ≤ hi := by
  omega

end Vive.Std.MutableSliceTakes
