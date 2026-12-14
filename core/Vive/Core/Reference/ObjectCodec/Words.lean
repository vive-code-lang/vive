-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Writes
import Vive.Core.Reference.Operands

/-! Store and decode the scalar members of native objects. -/
namespace Vive.Core.Reference.ObjectCodec

/-- Byte positions are in increasing significance order. -/
@[inline] def lane (v : UInt64) (i : Nat) := (v >>> (8 * i).toUInt64).toUInt8

@[inline] def place (x : UInt8) (i : Nat) := x.toUInt64 <<< (8 * i).toUInt64

@[inline] def word (byte : Nat → UInt8) (n : Nat) :=
  n.fold (fun i _ v => v ||| place (byte i) i) 0

/-- The packed word of a single object scalar. -/
@[inline] def gather (data : ByteArray) (off n : Nat) := word (fun i => data[off+i]!) n

@[inline] def spread (raw : UInt64) (data : ByteArray) (off n : Nat) :=
  CopyBytes.writeBytes data off (lane raw) n

def decode (ty : Ty) (bits : UInt64) : Option Value := do
  match ty with
  | .fp p => return .fp p (BitVec.ofNat p.width bits.toNat)
  | .boolean => guard (bits ≤ 1); return .word bits
  | _ =>
    let d ← ty.intDomain?
    let value := d.rep.decode bits
    guard (d.contains value)
    return integerValue d (intWord value)

end Vive.Core.Reference.ObjectCodec
