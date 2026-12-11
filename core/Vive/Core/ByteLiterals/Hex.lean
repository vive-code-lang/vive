-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Core.ByteLiterals

def hex (c : Char) : Option Nat := do
  if '0' ≤ c && c ≤ '9' then return c.toNat - '0'.toNat
  let c := c.toLower
  if 'a' ≤ c && c ≤ 'f' then return 10 + c.toNat - 'a'.toNat
  none

/-- Headers, byte escapes and package symbols use two lowercase digits per byte. -/
def appendHexByte (out : String) (b : UInt8) : String :=
  (out.push (b.toNat / 16).digitChar).push (b.toNat % 16).digitChar

end Vive.Core.ByteLiterals
