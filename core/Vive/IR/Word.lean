-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IR.Instruction

namespace Vive.IR

inductive Arg where
  | lit (value : UInt64)
  | reg (slot : Nat)
  deriving Repr, Inhabited, DecidableEq, Hashable

inductive Cmp where | eq | lt | le
  deriving Repr, Inhabited

def Cmp.eval (f : Cmp) (a b : UInt64) : Bool := match f with
  | .eq => a == b | .lt => a < b | .le => a ≤ b

/-- Width of a scalar operation or of a table element. -/
inductive WordWidth where | u8 | u16 | u32 | u64
  deriving BEq, Repr, Inhabited

def WordWidth.bits : WordWidth → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64

def WordWidth.parseBits : String → Except String WordWidth
  | "8" => pure .u8 | "16" => pure .u16 | "32" => pure .u32 | "64" => pure .u64
  | s => throw s!"expected a static word width of 8, 16, 32 or 64, got '{s}'"

/-- Interpret the low bits as a signed integer, shift toward negative infinity
    and encode the result in a full word. The count is reduced modulo the width. -/
def WordWidth.signedShift (width : WordWidth) (raw count : UInt64) : UInt64 := Id.run do
  let modulus := 2 ^ width.bits
  let value := raw.toNat % modulus
  let signed : Int := if value < modulus / 2 then .ofNat value else Int.ofNat value - .ofNat modulus
  let shifted := signed / Int.ofNat (2 ^ (count.toNat % width.bits))
  return (shifted % Int.ofNat (2^64)).toNat.toUInt64

inductive Bin : Frame → Type where
  | add {frame} : Bin frame
  | sub {frame} : Bin frame
  | mul {frame} : Bin frame
  | band {frame} : Bin frame
  | bor {frame} : Bin frame
  | xor {frame} : Bin frame
  | shl {frame} : Bin frame
  | shr {frame} : Bin frame
  | mulHi : Bin .localSlots
  | order : Bin .localSlots
  | ashr (width : WordWidth) : Bin .localSlots
  deriving Repr

instance : Inhabited (Bin frame) := ⟨.add⟩

def Bin.common? : String → Option (Bin frame)
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul
  | "and" => some .band | "or" => some .bor | "xor" => some .xor
  | "shl" => some .shl | "shr" => some .shr | _ => none

def Cmp.parse? : String → Option Cmp
  | "eq" => some .eq | "lt" => some .lt | "le" => some .le | _ => none

def Bin.eval (f : Bin frame) (a b : UInt64) : UInt64 := match f with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .band => a &&& b | .bor => a ||| b | .xor => a ^^^ b
  | .shl => a <<< (b % 64) | .shr => a >>> (b % 64)
  | .mulHi => UInt64.ofNat (a.toNat * b.toNat / 2^64)
  | .order => if a < b then 0 else if a == b then 1 else 2
  | .ashr width => width.signedShift a b

end Vive.IR
