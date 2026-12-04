-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Runs.Representation

/-! The emitted writer stamps the tag at byte zero and copies each
interval to two complete, disjoint words. The unaligned reader
recovers both endpoints, preserving their original index order. -/
namespace Vive.C.Resources.Runs

open Metadata (Bytes Order)

def lo (j : Nat) := positions.first.eval j
def hi (j : Nat) := positions.stop.eval j

theorem edges (j : Nat) : 0 < lo j ∧ lo j+8 = hi j ∧ hi j+8 = lo (j+1) := by
  simp only [lo,hi,positions,Offset.eval]
  omega

theorem pair (order : Order) (m : Bytes) (j : Nat) (r : Interval) :
    positions.read order (positions.put order j r m) j = r := by
  have pos := edges j
  have a : Metadata.read order (positions.put order j r m) (lo j) = r.lo := by
    apply Metadata.recovers
    intro i eight
    change Metadata.write order (Metadata.write order m (lo j) r.lo) (hi j) r.hi (lo j+i) = _
    rw [Metadata.outside (by omega),Metadata.lane _ eight]
  have b : Metadata.read order (positions.put order j r m) (hi j) = r.hi := Metadata.saved ..
  change Interval.mk (Metadata.read _ _ (lo j)) (Metadata.read _ _ (hi j)) = _
  rw [a,b]

theorem before (order : Order) (index : k < lo j) (m : Bytes) (runs : List Interval) :
    positions.write order j runs m k = m k := by
  induction runs generalizing j m with
  | nil => rfl
  | cons x xs ih =>
    have bounds := edges j
    rw [Pair.write,ih (by omega)]
    change Metadata.write order (Metadata.write order m (lo j) x.lo) (hi j) x.hi k = _
    rw [Metadata.outside (by omega),Metadata.outside (by omega)]

private theorem retained (order : Order) (m : Bytes) (rs : List Interval) (j : Nat) :
    positions.read order (positions.write order (j+1) rs m) j = positions.read order m j := by
  have bounds := edges j
  have keep (base : Nat) (end_ : base+8 ≤ lo (j+1)) :
      Metadata.read order (positions.write order (j+1) rs m) base = Metadata.read order m base := by
    apply Metadata.equal
    intro i inside
    apply before
    omega
  unfold Pair.read
  rw [keep _ (by change lo j+8 ≤ _; omega),keep _ (by change hi j+8 ≤ _; omega)]

theorem written (order : Order) (m : Bytes) (rs : List Interval) (j : Nat) :
    Stored (positions.read order (positions.write order j rs m)) j rs := by
  induction rs generalizing j m with
  | nil => intro i r found; simp at found
  | cons r rest ih =>
    intro i x found
    rw [Pair.write]
    cases i with
    | zero =>
      cases Option.some.inj found
      exact (retained order _ rest j).trans (pair order m j r)
    | succ k =>
      rw [show j+(k+1) = (j+1)+k by omega]
      exact ih _ _ k _ found

theorem stores (room : 49 ≤ cap) (legal : xs.length ≤ 3) (order_ : sorted xs) :
    Encodes order cap (expected.write order m xs) (.runs xs) := by
  apply Encodes.runs room legal _ (written order _ xs 0) order_
  change (positions.write _ 0 xs _ 0).toNat = _
  rw [before _ (edges 0).1]
  change (2+xs.length)%256=_
  omega

end Vive.C.Resources.Runs
