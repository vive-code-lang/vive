-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values
import Vive.BitCount.Scan

/-! Word-counting calls in a scalar C definition. The formal parameter
    conversion happens before the scan. -/
namespace Vive.C.Scalar

inductive Counter where
  | full (side : BitEnd)
  | from32 (side : BitEnd)
  deriving Repr, DecidableEq

def Counter.side : Counter → BitEnd
  | .full s | .from32 s => s

abbrev CType.u32 : CType := .fixed ⟨false,.u32⟩

def Counter.parameter : Counter → CType
  | .full _ => .u64
  | .from32 _ => .u32

def Counter.parse? : String → Option Counter
  | "vv_clz64" => some (.full .high)
  | "vv_ctz64" => some (.full .low)
  | "vv_clz64_from32" => some (.from32 .high)
  | "vv_ctz64_from32" => some (.from32 .low)
  | _ => none

def Counter.apply (f : Counter) (arg : Number) : Number :=
  ⟨.u64,BitCount.scan f.side 64 (f.parameter.pattern arg.val)⟩

def Counter.builtin? : String → Option Counter
  | "__builtin_clzll" => some (.full .high)
  | "__builtin_ctzll" => some (.full .low)
  | "__builtin_clz" => some (.from32 .high)
  | _ => none

/-- The compiler builtin is undefined at zero. Its count refers to
    the width of its parameter, which may differ from the result width. -/
def Counter.intrinsic (f : Counter) (arg : Number) : Option Number :=
  let value := f.parameter.pattern arg.val
  if value = 0 then none else some ⟨.int,BitCount.scan f.side f.parameter.bits value⟩

end Vive.C.Scalar
