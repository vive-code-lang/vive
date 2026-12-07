-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Transpose

namespace Vive.Core.Loops.Affine

/-- Estimate the number of disjoint byte ranges along one axis of a group.
    Broadcasts, overlapping cells and adjacent cells share a range. -/
def accessRuns (count stride divisor width : Nat) : Nat :=
  if stride ≤ width then 1 else 1 + (count - 1) / divisor

def Region.accessSpans (r : Region) (rows cols : Nat) : Nat :=
  r.stages.foldl (init := 0) fun total stage => stage.accesses.foldl (init := total) fun n a =>
    let x := accessRuns cols a.address.column a.address.columnDivisor a.width
    let y := accessRuns rows a.address.row a.address.rowDivisor a.width
    n + min (rows*x) (cols*y)

/-- Bound the logical block by its source dimensions. The permutation
    exchanges groups of one, two and four elements, for an eight-point side. -/
def Region.tileWidth (r : Region) (kind : Kind) : Nat :=
  let fit := fun (n : Nat) (cap : Option Nat) => max 1 (cap.elim n (min n))
  match kind with
  | .strip => fit 8 r.caps.columns
  | .tile => fit (fit 8 r.caps.columns) r.caps.rows
  | _ => 1

end Vive.Core.Loops.Affine
