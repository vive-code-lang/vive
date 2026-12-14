-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Memory

namespace Vive.C.Views.Search.Fast

/-- The distance to the first byte equal to the sought word, or the
    count on an exhausted span. This includes the leading byte tests. -/
def skip (src : Views.Descriptor) (heap : Views.Heap) (key : UInt64) (start count : Nat) : Option Nat :=
  if key.toNat > 255 then some count else go key.toUInt8.toUInt64 start 0 count
where
  go (key : UInt64) (start offset : Nat) : Nat → Option Nat
    | 0 => some offset
    | n+1 => do
      let b ← src.load? heap (start+offset).toUInt64
      if b.toUInt64 == key then return offset
      go key start (offset+1) n

end Vive.C.Views.Search.Fast
