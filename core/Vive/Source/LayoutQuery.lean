-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Source

/-- Compile-time properties of a value's inline representation. -/
inductive LayoutQuery where
  | size | align | plain
  | width | bitMask | msbMask | signed | fractionBits | exponentBits | bias
  deriving BEq, DecidableEq, Repr, Inhabited

namespace LayoutQuery

def op : LayoutQuery → String
  | .size => "type.size"
  | .align => "type.align"
  | .plain => "type.all_bits_valid"
  | .width => "type.bit_width"
  | .bitMask => "type.bit_mask"
  | .msbMask => "type.msb_mask"
  | .signed => "type.is_signed"
  | .fractionBits => "type.fraction_bits"
  | .exponentBits => "type.exponent_bits"
  | .bias => "type.exponent_bias"

def fromOp? (key : String) : Option LayoutQuery :=
  if key.front == 't' then
    match key with
    | "type.size" => some .size
    | "type.align" => some .align
    | "type.all_bits_valid" => some .plain
    | "type.bit_width" => some .width
    | "type.bit_mask" => some .bitMask
    | "type.msb_mask" => some .msbMask
    | "type.is_signed" => some .signed
    | "type.fraction_bits" => some .fractionBits
    | "type.exponent_bits" => some .exponentBits
    | "type.exponent_bias" => some .bias
    | _ => none
  else none

theorem fromOp?_iff : fromOp? key = some q ↔ key = q.op := by
  constructor
  · intro read
    unfold fromOp? at read
    split at read
    · split at read <;> cases read <;> rfl
    · cases read
  · rintro rfl
    cases q <;> rfl

def fromCall? : String → Option LayoutQuery
  | "sizeof" => some .size
  | "alignof" => some .align
  | "all_bits_valid" => some .plain
  | _ => none

def typeOperand (op : String) (index : Nat) := index == 2 && (fromOp? op).isSome

end LayoutQuery
end Vive.Source
