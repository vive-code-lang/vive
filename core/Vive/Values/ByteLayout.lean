import Vive.Values.IR.Program

/-! Byte layout names, shifts and representable buffer extents. -/
namespace Vive.Values

def ByteLayout.parse : String → Result ByteLayout
  | "u8" => .ok .u8 | "u16le" => .ok .u16le | "u16be" => .ok .u16be
  | "u24le" => .ok .u24le | "u24be" => .ok .u24be
  | "u32le" => .ok .u32le | "u32be" => .ok .u32be
  | "u48le" => .ok .u48le | "u48be" => .ok .u48be
  | "u64le" => .ok .u64le | "u64be" => .ok .u64be
  | s => .error s!"unknown byte layout '{s}'"

def ByteLayout.spelling (layout : ByteLayout) : String :=
  if layout == .u8 then "u8"
  else "u" ++ toString (8 * layout.bytes) ++ (if layout.bigEndian then "be" else "le")

def ByteLayout.shiftAt (layout : ByteLayout) (offset : Nat) :=
  8 * (if layout.bigEndian then layout.bytes - 1 - offset else offset)

/-- The minimum admissible host length, when it is representable. -/
def byteExtent? (stop : Nat) : Option UInt64 :=
  if stop < UInt64.size then some stop.toUInt64 else none

theorem byteExtent?_fits (stop : Nat) (len : UInt64) :
    (∃ word, byteExtent? stop = some word ∧ word ≤ len) ↔ stop ≤ len.toNat := by
  by_cases fits : stop < UInt64.size
  · simp [byteExtent?, fits, UInt64.le_iff_toNat_le, Nat.mod_eq_of_lt fits]
  · have outside : ¬ stop ≤ len.toNat := by
      exact fun inside => fits (Nat.lt_of_le_of_lt inside len.toNat_lt)
    simp [byteExtent?, fits, outside]

def ByteLayout.literalEnd? (layout : ByteLayout) (offset : UInt64) : Option UInt64 :=
  byteExtent? (offset.toNat + layout.bytes)

theorem ByteLayout.literalEnd?_fits (layout : ByteLayout) (offset len : UInt64) :
    (∃ stop, layout.literalEnd? offset = some stop ∧ stop ≤ len) ↔
      offset.toNat + layout.bytes ≤ len.toNat := byteExtent?_fits _ _

end Vive.Values
