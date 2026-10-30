import Lean.Elab.Tactic.Omega

namespace Vive.Std.DisjointRanges

/-- On success both granted windows are within the existing parent. Neither
    absolute start nor endpoint can overflow the machine-word address space. -/
theorem within_parent (base size a b c d limit : Nat)
    (parent : base + size ≤ limit) (ab : a ≤ b) (cd : c ≤ d)
    (bSize : b ≤ size) (dSize : d ≤ size) :
    base + a + (b-a) = base + b ∧ base + c + (d-c) = base + d ∧
    base + b ≤ limit ∧ base + d ≤ limit := by omega

/-- This is Rust's half-open overlap predicate, including empty intervals
    strictly inside another interval. The separation test preserves input order. -/
theorem separation (a b c d : Nat) :
    (b ≤ c ∨ d ≤ a) ↔ ¬ (a < d ∧ c < b) := by omega

theorem no_common_resident (base a b c d i : Nat)
    (separate : b ≤ c ∨ d ≤ a) :
    ¬ (base+a ≤ i ∧ i < base+b ∧ base+c ≤ i ∧ i < base+d) := by omega

end Vive.Std.DisjointRanges
