-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Bits
import Vive.IEEE.Formula

/-! C scalar types, numeric casts and raw IEEE bit transport. -/
namespace Vive.IEEE

def Precision.cType : Precision → String
  | .binary32 => "float" | .binary64 => "double"

def InputKind.cType : InputKind → String
  | .fp p => p.cType
  | .i32 => "int32_t" | .u32 => "uint32_t" | .i64 => "int64_t" | .u64 => "uint64_t"

def Precision.cLoad (p : Precision) (bits : String) : String :=
  s!"vv_ieee_{p.spelling}({bits})"

def Precision.cBits (p : Precision) (value : String) : String :=
  s!"vv_ieee_bits{p.width}({value})"

def Precision.cCast (p : Precision) (value : String) : String :=
  "(" ++ p.cType ++ ")" ++ value

end Vive.IEEE
