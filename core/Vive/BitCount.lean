import Std

namespace Vive

/-- Count zeros from either end of a 64-bit word. Zero has 64 zero bits. -/
inductive BitEnd where
  | high | low
  deriving Repr, Inhabited, DecidableEq

def BitEnd.count (side : BitEnd) (v : UInt64) : UInt64 :=
  if v == 0 then 64 else match side with
  | .high => (63 - v.toNat.log2).toUInt64
  | .low => (v &&& (0 - v)).toNat.log2.toUInt64

theorem BitEnd.count_le (side : BitEnd) (v : UInt64) : (side.count v).toNat ≤ 64 := by
  unfold count
  split
  · decide
  · cases side with
    | high =>
      apply Nat.le_trans (Nat.mod_le ..)
      omega
    | low =>
      apply Nat.le_trans (Nat.mod_le ..)
      have h := UInt64.toNat_lt (v &&& (0 - v))
      have bound : (v &&& (0 - v)).toNat.log2 < 64 := by
        by_cases hz : (v &&& (0 - v)).toNat = 0
        · rw [hz, Nat.log2_zero]; decide
        · exact (Nat.log2_lt (by omega)).2 h
      omega

end Vive
