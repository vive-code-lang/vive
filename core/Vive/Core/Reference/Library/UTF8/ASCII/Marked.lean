-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.First

/-! The least significant set bit of the high-bit mask lies
    in the first non-ASCII byte of a little-endian word. -/
namespace Vive.Core.Reference.Library.UTF8.ASCII
open Bytes.Lanes

private theorem marker (x : UInt64) (lt : i<8) : lane (x &&& high) i=0 ↔ flag x i=false := by
  rw [band,highAt lt,flag]
  exact byByte (P:=fun b => b &&& 128=0 ↔ mark b=false) (by decide +kernel) _

theorem clear (x : UInt64) : x &&& high = 0 ↔ ∀ i<8, flag x i=false := by
  constructor
  · intro e i h; apply (marker x h).mp; rw [e,zeroAt]
  · intro ok; apply equal; intro i lt
    rw [zeroAt,marker x lt]; exact ok i lt

theorem firstByte (x : UInt64) (k : i<8) (hit : flag x i=true)
    (earlier : ∀ j<i, flag x j=false) :
    (Vive.BitEnd.low.count (x &&& high)).toNat/8=i := by
  apply firstNonzero _ k
  · intro e; have h := (marker x k).mp e; rw [hit] at h; contradiction
  · intro j lt; exact (marker x (by omega)).mpr (earlier j lt)

end Vive.Core.Reference.Library.UTF8.ASCII
