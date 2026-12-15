-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Hex
import Vive.Core.IR.ByteLayout

namespace Vive.Surface.Frame

structure BytePool where
  size : Nat
  layout : Core.ByteLayout
  offsets : String
  payload : String

/-- Pack each word's low bytes in little-endian order for a literal load. -/
def BytePool.words (values : Array Nat) (width : Nat) : String :=
  (values.foldl (fun out n => put width n.toUInt64 out) "b\"").push '"'
where
  @[inline] plain (c : Char) := c ≥ ' ' && c ≤ '~' && c != '"' && c != '\\'
  put : Nat → UInt64 → String → String
    | 0, _, out => out
    | i+1, n, out =>
      let b := n.toUInt8
      let c := inline Char.ofUInt8 b
      let out := if plain c then out.push c else
        if b == 0 then out ++ "\\0" else Core.ByteLiterals.appendHexByte (out ++ "\\x") b
      put i (n >>> 8) out

/-- Select the smallest native load that represents the final offset. -/
def BytePool.layoutFor (limit : Nat) : Core.ByteLayout :=
  if limit < 2^8 then .u8 else if limit < 2^16 then .u16le else if limit < 2^32 then .u32le else .u64le

/-- Append one encoded cell and record the end of its decoded bytes. -/
@[inline] def BytePool.append (width : String → Nat) (buf : String × Array Nat) (part : String) :=
  let (old,ends) := buf
  let text := old ++ part
  (text,ends.push (width text))

end Vive.Surface.Frame
