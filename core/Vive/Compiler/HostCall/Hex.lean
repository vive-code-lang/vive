-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Hex
import Vive.Core.Result

namespace Vive.Compiler.HostCall
open Core

def decodeHex (text : String) : Result ByteArray :=
  loop 0 (ByteArray.emptyWithCapacity (text.utf8ByteSize / 2))
where
  loop (pos : String.Pos) (result : ByteArray) :=
    if stop : text.atEnd pos then .ok result else
    let low := text.next' pos stop
    if last : text.atEnd low then .error "hex input needs two digits per byte" else
    match ByteLiterals.hex (text.get' pos stop), ByteLiterals.hex (text.get' low last) with
    | some hi, some lo => loop (text.next' low last) (result.push (hi * 16 + lo).toUInt8)
    | _, _ => .error "expected a hexadecimal byte"
  termination_by text.utf8ByteSize - pos.byteIdx
  decreasing_by
    exact Nat.sub_lt_sub_left (Nat.gt_of_not_le (mt decide_eq_true stop))
      (Nat.lt_trans (text.lt_next pos) (text.lt_next (text.next pos)))

end Vive.Compiler.HostCall
