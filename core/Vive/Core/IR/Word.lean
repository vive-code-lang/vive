-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Model

namespace Vive.Core.IR

inductive Arg where
  | lit (value : UInt64)
  | reg (slot : Nat)
  deriving Repr, Inhabited, DecidableEq, Hashable

inductive Cmp where | eq | lt | le
  deriving Repr, Inhabited, DecidableEq, Hashable

def Cmp.eval (f : Cmp) (a b : UInt64) : Bool := match f with
  | .eq => a == b | .lt => a < b | .le => a ≤ b

/-- Width of a scalar operation or of a table element. -/
inductive WordWidth where | u8 | u16 | u32 | u64
  deriving BEq, DecidableEq, Repr, Inhabited

def WordWidth.bits : WordWidth → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64

/-- Interpret the low bits as a signed integer, shift toward negative infinity
    and encode the result in a full word. The count is reduced modulo the width. -/
def WordWidth.signedShift (width : WordWidth) (raw count : UInt64) : UInt64 := Id.run do
  let modulus := 2 ^ width.bits
  let value := raw.toNat % modulus
  let signed : Int := if value < modulus / 2 then .ofNat value else Int.ofNat value - .ofNat modulus
  let shifted := signed / Int.ofNat (2 ^ (count.toNat % width.bits))
  return (shifted % Int.ofNat (2^64)).toNat.toUInt64

inductive Bin where
  | add | sub | mul | band | bor | xor | shl | shr | mulHi | order
  | ashr (width : WordWidth)
  | lanes (op : LaneOp) (width : LaneWidth)
  deriving Repr, Inhabited

def Bin.eval (f : Bin) (a b : UInt64) : UInt64 := match f with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .band => a &&& b | .bor => a ||| b | .xor => a ^^^ b
  | .shl => a <<< (b % 64) | .shr => a >>> (b % 64)
  | .mulHi => UInt64.ofNat (a.toNat * b.toNat / 2^64)
  | .order => if a < b then 0 else if a == b then 1 else 2
  | .ashr width => width.signedShift a b
  | .lanes op width => op.eval width a b

end Vive.Core.IR
