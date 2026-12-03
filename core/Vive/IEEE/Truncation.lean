-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE

namespace Vive.IEEE

/-- Encoding of the first positive power of two outside an integer range
    with this many magnitude bits. -/
def Precision.integerLimit (p : Precision) (bits : Nat) : Nat :=
  (p.bias.toNat + bits) * p.unit

/-- Unsigned truncation admits negative fractions whose integer part is zero. -/
def truncWord? (p : Precision) (bits : Raw p) : Option UInt64 := do
  let .finite negative m e := decode p bits | none
  let q := (m <<< e.toNat) >>> (-e).toNat
  guard ((!negative || q == 0) && q < UInt64.size)
  return q.toUInt64

end Vive.IEEE
