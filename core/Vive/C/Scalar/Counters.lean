-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values
import Vive.BitCount.Scan

/-! Word-counting calls in a scalar C definition. The formal parameter
    conversion happens before the scan. -/
namespace Vive.C.Scalar

def Counter.apply (f : Counter) (arg : Number) : Number :=
  ⟨.u64,BitCount.scan f.side 64 (f.parameter.pattern arg.val)⟩

/-- The compiler builtin is undefined at zero. Its count refers to
    the width of its parameter, which may differ from the result width. -/
def Counter.intrinsic (f : Counter) (arg : Number) : Option Number :=
  let value := f.parameter.pattern arg.val
  if value = 0 then none else some ⟨.int,BitCount.scan f.side f.parameter.bits value⟩

end Vive.C.Scalar
