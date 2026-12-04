-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Words

namespace Vive.Core.Native.ScalarC.Low
open Vive.C.Scalar
open Workers (Formula)

/-- Two expressions produced specifically for a narrow destination.
    Low literals can be truncated at compilation time. Modular
    computations can use 32-bit arithmetic on 32-bit operands. -/
def reducedAt (h : Homes) : Formula → Option Expr
  | .word (.lit n) => some (.literal .u64 n.toUInt32.toNat)
  | .binary op x y => do
    guard (LowWord.modular op)
    return Workers.wordBinary op (Workers.small (← h.arg x)) (Workers.small (← h.arg y))
  | _ => none

end Vive.Core.Native.ScalarC.Low
