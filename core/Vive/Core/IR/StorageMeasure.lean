-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

/-! Built-in length and capacity queries shared by field resolution
    and the symbolic collection reader. -/
namespace Vive.Core

inductive StorageMeasure where
  | len | capacity | slotsLen | slotsCapacity

@[inline] def StorageMeasure.op (measure : StorageMeasure) (dst src : Nat) : Op :=
  match measure with
  | .len => .len dst src
  | .capacity => .capacity dst src
  | .slotsLen => .slen dst src
  | .slotsCapacity => .scap dst src

end Vive.Core
