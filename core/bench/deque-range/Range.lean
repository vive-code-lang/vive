import Std

namespace Vive.Std.DequeRange

/-- Rebasing to the checked half-open interval preserves the original
    physical coordinate across either end of the ring. -/
theorem rebased (head start offset capacity : Nat) :
    ((head + start) % capacity + offset) % capacity = (head + (start + offset)) % capacity := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem endpoints (start stop consumed : Nat) (valid : start ≤ stop)
    (live : consumed < stop - start) :
    start ≤ start + consumed ∧ start + consumed < stop ∧
    start ≤ stop - consumed - 1 ∧ stop - consumed - 1 < stop := by omega

/-- A live endpoint on a rounded nonempty ring fits before the word modulus;
    the power-of-two mask can select its physical position without truncation. -/
theorem live_sum_fits (head start stop offset cap : Nat)
    (inside : head < cap) (bound : stop ≤ cap)
    (live : offset < stop - start) (size : cap ≤ 2^63) :
    head + start + offset < 2^64 := by omega

end Vive.Std.DequeRange
