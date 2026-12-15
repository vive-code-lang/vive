-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Core.ByteLiterals

/-- Unsigned offsets test both ends of each ASCII range. Bit 5 maps A–F to a–f. -/
@[inline] def hex (c : Char) : Option Nat :=
  let digit := c.val - '0'.val
  if digit < 10 then some digit.toNat else
  let letter := (c.val ||| 0x20) - 'a'.val
  if letter < 6 then some (letter + 10).toNat else none

/-- Headers, byte escapes and package symbols use two lowercase digits per byte. -/
def appendHexByte (out : String) (b : UInt8) : String :=
  (out.push (digit (b / 16))).push (digit b)
where
  @[inline] digit (n : UInt8) :=
    inline Char.ofUInt8 ("0123456789abcdef".getUtf8Byte (n.toNat % 16) (Nat.mod_lt _ (by decide)))

end Vive.Core.ByteLiterals
