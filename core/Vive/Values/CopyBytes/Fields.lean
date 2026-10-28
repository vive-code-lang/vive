import Vive.Values.Reference.Operations

/-! Byte identity and value bounds for reads in each field layout. -/
namespace Vive.Values.CopyBytes
open Reference

set_option maxHeartbeats 4000000 in
/-- A load followed by a store in the same layout preserves each source byte. -/
theorem lane_roundtrip (view : ByteView) (m : Memory) (i lane : Nat) (layout : ByteLayout)
    (inside : lane < layout.bytes) :
    (view.wordAt m i layout >>> (layout.shiftAt lane).toUInt64).toUInt8 =
      m.regions[view.region]![view.start + i + lane]! := by
  have small : lane < 8 := by cases layout <;> simp [ByteLayout.bytes] at inside <;> omega
  have choices : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨ lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 := by omega
  rcases choices with h | h | h | h | h | h | h | h <;> subst lane <;> cases layout <;>
    simp [ByteLayout.bytes] at inside
  all_goals simp [ByteView.wordAt,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes,
    Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure]
  all_goals apply UInt8.toBitVec_inj.mp
  all_goals simp only [UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt8.toBitVec_or]
  all_goals apply BitVec.eq_of_getLsbD_eq; intro bit bound
  all_goals
    have bits : bit=0 ∨ bit=1 ∨ bit=2 ∨ bit=3 ∨ bit=4 ∨ bit=5 ∨ bit=6 ∨ bit=7 := by omega
    rcases bits with h|h|h|h|h|h|h|h <;> subst bit <;>
      simp [BitVec.ushiftRight_eq',BitVec.shiftLeft_eq',BitVec.getLsbD_setWidth,← BitVec.getLsbD_eq_getElem]

private theorem shifted_lt (b : UInt8) {shift bits : Nat} (inside : 8+shift ≤ bits) :
    (b.toNat <<< shift) % 2^64 < 2^bits := by
  apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
  rw [Nat.shiftLeft_eq]
  calc
    b.toNat * 2^shift < 2^8 * 2^shift := Nat.mul_lt_mul_of_pos_right (UInt8.toNat_lt _) (Nat.two_pow_pos _)
    _ = 2^(8+shift) := (Nat.pow_add ..).symm
    _ ≤ 2^bits := Nat.pow_le_pow_right (by decide) inside

private theorem unshifted_lt (b : UInt8) {bits : Nat} (inside : 8 ≤ bits) : b.toNat < 2^bits :=
  Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by decide) inside)

theorem value_fits (view : ByteView) (m : Memory) (i : Nat) (layout : ByteLayout) :
    view.wordAt m i layout ≤ layout.maxValue := by
  have max : layout.maxValue.toNat + 1 = 2^(8*layout.bytes) := by cases layout <;> decide
  apply UInt64.le_iff_toNat_le.mpr
  suffices (view.wordAt m i layout).toNat < 2^(8*layout.bytes) by omega
  cases layout
  case u64le => exact UInt64.toNat_lt _
  case u64be => exact UInt64.toNat_lt _
  all_goals simp [ByteView.wordAt,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes,
    Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure]
  case u8 => exact UInt8.toNat_lt _
  case u16le => exact Nat.or_lt_two_pow (unshifted_lt (bits := 16) _ (by decide)) (shifted_lt _ (by decide))
  case u16be => exact Nat.or_lt_two_pow (shifted_lt (bits := 16) _ (by decide)) (unshifted_lt _ (by decide))
  case u24le => exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (unshifted_lt (bits := 24) _ (by decide))
    (shifted_lt _ (by decide))) (shifted_lt _ (by decide))
  case u24be => exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (shifted_lt (bits := 24) _ (by decide))
    (shifted_lt _ (by decide))) (unshifted_lt _ (by decide))
  case u32le => exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (unshifted_lt (bits := 32) _ (by decide)) (shifted_lt _ (by decide))) (shifted_lt _ (by decide))) (shifted_lt _ (by decide))
  case u32be => exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (shifted_lt (bits := 32) _ (by decide)) (shifted_lt _ (by decide))) (shifted_lt _ (by decide))) (unshifted_lt _ (by decide))
  case u48le | u48be =>
    refine Nat.or_lt_two_pow (n := 48) (Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_) ?_) ?_
    all_goals first | exact shifted_lt (bits := 48) _ (by decide) | exact unshifted_lt (bits := 48) _ (by decide)

end Vive.Values.CopyBytes
