import Std

namespace Vive.Std.Utf16

/-- The two octets in Utf16Unit recover every representable code unit. -/
theorem octets {u : Nat} (width : u < 65536) :
    u % 256 < 256 ∧ u / 256 < 256 ∧ u % 256 + u / 256 * 256 = u := by
  omega

def decodePair (high low : Nat) : Nat :=
  65536 + (high - 55296) * 1024 + (low - 56320)

def highUnit (scalar : Nat) : Nat := 55296 + (scalar - 65536) / 1024
def lowUnit (scalar : Nat) : Nat := 56320 + (scalar - 65536) % 1024

/-- A legal surrogate pair decodes to a supplementary scalar. Its two
    ten-bit fields recover their original code units when re-encoded. -/
theorem pair_roundtrip {high low : Nat} (h : 55296 ≤ high ∧ high < 56320)
    (l : 56320 ≤ low ∧ low < 57344) :
    65536 ≤ decodePair high low ∧ decodePair high low ≤ 1114111 ∧
    highUnit (decodePair high low) = high ∧ lowUnit (decodePair high low) = low := by
  unfold decodePair highUnit lowUnit
  omega

/-- The encoder emits one high and one low surrogate for every
    supplementary scalar, including U+10000 and U+10FFFF. -/
theorem scalar_roundtrip {s : Nat} (h : 65536 ≤ s ∧ s ≤ 1114111) :
    55296 ≤ highUnit s ∧ highUnit s < 56320 ∧
    56320 ≤ lowUnit s ∧ lowUnit s < 57344 ∧
    decodePair (highUnit s) (lowUnit s) = s := by
  unfold decodePair highUnit lowUnit
  omega

/-- Available room is sufficient to skip both growth and its overflow check. -/
theorem spare_capacity {length capacity limit extra : Nat} (live : length ≤ capacity)
    (fits : capacity ≤ limit) :
    extra ≤ capacity - length ↔ length + extra ≤ capacity ∧ length + extra ≤ limit := by
  omega

end Vive.Std.Utf16
