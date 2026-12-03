-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values
import Vive.BitCount.Scan

/-! Word-counting calls in a scalar C definition. The formal parameter
    conversion happens before the scan. -/
namespace Vive.C.Scalar

inductive Counter where
  | full (side : BitEnd)
  | from32
  deriving Repr, DecidableEq

def Counter.side : Counter → BitEnd
  | .full s => s
  | .from32 => .high

abbrev CType.u32 : CType := .fixed ⟨false,.u32⟩

def Counter.parameter : Counter → CType
  | .full _ => .u64
  | .from32 => .u32

def Counter.parse? : String → Option Counter
  | "vv_clz64" => some (.full .high)
  | "vv_ctz64" => some (.full .low)
  | "vv_clz64_from32" => some .from32
  | _ => none

def Counter.apply (f : Counter) (arg : Number) : Number :=
  ⟨.u64,BitCount.scan f.side 64 (f.parameter.pattern arg.val)⟩

end Vive.C.Scalar
