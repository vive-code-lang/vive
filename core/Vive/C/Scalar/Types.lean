-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

/-! Integer types of the scalar C target. A signed 32-bit object uses
    the same representation as an int. -/
namespace Vive.C.Scalar

inductive CType where
  | fixed (rep : Core.IntRep)
  | wide | uwide | boolean
  deriving DecidableEq, Repr

attribute [local csimp] Core.shiftPowers_eq

namespace CType

abbrev int : CType := .fixed ⟨true,.u32⟩
abbrev i64 : CType := .fixed ⟨true,.u64⟩
abbrev u64 : CType := .fixed ⟨false,.u64⟩

/-- Value width for integer conversion and promotion. -/
def bits : CType → Nat
  | .fixed r => r.bits
  | .wide | .uwide => 128
  | .boolean => 1

def signed : CType → Bool
  | .fixed r => r.signed
  | .wide => true
  | .uwide | .boolean => false

/-- C conversions frequently need the modulus or high bit of a word. -/
@[simp] abbrev pow2 (width : Nat) : Int := 2 ^ width

@[inline] private def bit (width : Nat) : Int := Int.ofNat (1 <<< width)

@[csimp] private theorem pow2_eq_bit : pow2 = bit := by
  funext width
  simp [pow2,bit,Nat.shiftLeft_eq,Int.natCast_pow]

def lower (t : CType) : Int := if t.signed then -(pow2 (t.bits - 1)) else 0
def upper (t : CType) : Int := pow2 (if t.signed then t.bits - 1 else t.bits) - 1
abbrev Fits (t : CType) (n : Int) := t.lower ≤ n ∧ n ≤ t.upper

def parse? : String → Option CType
  | "_Bool" | "bool" => some .boolean
  | "int" => some .int
  | "unsigned" => some (.fixed ⟨false,.u32⟩)
  | "int8_t" => some (.fixed ⟨true,.u8⟩)
  | "uint8_t" => some (.fixed ⟨false,.u8⟩)
  | "int16_t" => some (.fixed ⟨true,.u16⟩)
  | "uint16_t" => some (.fixed ⟨false,.u16⟩)
  | "int32_t" => some .int
  | "uint32_t" => some (.fixed ⟨false,.u32⟩)
  | "int64_t" => some .i64
  | "uint64_t" => some .u64
  | "__int128" => some .wide
  | "__uint128_t" => some .uwide
  | _ => none

end CType
end Vive.C.Scalar
