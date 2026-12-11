-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.IR

def WordWidth.parseBits : String → Except String WordWidth
  | "8" => pure .u8 | "16" => pure .u16 | "32" => pure .u32 | "64" => pure .u64
  | s => throw s!"expected a static word width of 8, 16, 32 or 64, got '{s}'"

/-- Full-width storage has two source spellings and one emitted width. -/
def WordWidth.storageName (ty : String) := if ty == "word" then "u64" else ty

def WordWidth.ofName? : String → Option WordWidth
  | "u8" => some .u8 | "u16" => some .u16 | "u32" => some .u32 | "u64" => some .u64
  | _ => none

def Bin.common? : String → Option Bin
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul
  | "and" => some .band | "or" => some .bor | "xor" => some .xor
  | "shl" => some .shl | "shr" => some .shr | _ => none

def Cmp.parse? : String → Option Cmp
  | "eq" => some .eq | "lt" => some .lt | "le" => some .le | _ => none

end Vive.Core.IR
