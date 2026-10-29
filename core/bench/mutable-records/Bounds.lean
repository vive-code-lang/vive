import Vive.Values.FixedGroupBounds

namespace RecordSpan

open Vive.Values.FixedGroups

/-- Opening by quotient bounds every later record without an overflowing product. -/
theorem field_end (base count stride len i field bytes : Nat)
    (start : base ≤ len) (size : count ≤ (len - base) / stride) (index : i < count)
    (inside : field + bytes ≤ stride) : base + i * stride + field + bytes ≤ len := by
  have fits := field_fits i count stride field bytes (len - base) index inside
    (quotient_extent count stride (len - base) size)
  omega

theorem records_disjoint (base stride i j : Nat) (ordered : i < j) :
    base + i * stride + stride ≤ base + j * stride := by
  have next := Nat.mul_le_mul_right stride (show i + 1 ≤ j by omega)
  simp only [Nat.add_mul, Nat.one_mul] at next
  omega

/-- The byte at position k after exchange comes from this position in the original. -/
def swapSource (a b width k : Nat) : Nat :=
  if a ≤ k && k < a + width then b + (k - a)
  else if b ≤ k && k < b + width then a + (k - b)
  else k

theorem swap_left (disjoint : a + width ≤ b) (inside : j < width) :
    swapSource a b width (a + j) = b + j := by
  simp [swapSource, show a + j < a + width by omega]

theorem swap_right (disjoint : a + width ≤ b) (inside : j < width) :
    swapSource a b width (b + j) = a + j := by
  simp [swapSource, show ¬ b + j < a + width by omega, show b + j < b + width by omega]

theorem outside (left : k < a ∨ a + width ≤ k) (right : k < b ∨ b + width ≤ k) :
    swapSource a b width k = k := by
  unfold swapSource
  split <;> (try split) <;> simp_all <;> omega

end RecordSpan
