-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.Native.PackedTranspose

def column (levels row : Nat) :=
  (List.range levels).foldl (fun index b => 2*index + ((row >>> b) &&& 1)) 0

def select (lanes bit row lane : Nat) :=
  let group := lane / (2*bit) * bit + lane % bit
  let half := if row &&& bit == 0 then 0 else lanes / 2
  group + half + (if lane &&& bit == 0 then 0 else lanes)

private def origin (lanes : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, row, lane => (row,lane)
  | stage+1, row, lane =>
    let bit := 2^stage
    let pick := select lanes bit row lane
    let low := row - (row &&& bit)
    origin lanes stage (if pick < lanes then low else low + bit) (pick % lanes)

/-- The source position in each emitted pack, for all used square tiles. -/
theorem ordered_columns : [1,2,3].all (fun depth =>
    let n := 2^depth
    (List.range n).all (fun j => (List.range n).all (fun i => origin n depth (column depth j) i == (i,j)))) = true := by
  decide

/-- Zip groups of 1, 2, 4, … lanes across pairs of rows. Each stage moves one
    axis bit into the lane index. The final registers are in bit-reversed column order. -/
def zip (lanes : Nat) (reg : Nat → Nat → String) : Array String := Id.run do
  let mut lines := #[]
  let levels := Nat.log2 lanes
  for stage in [:levels] do
    let bit := 2^stage
    for row in [:lanes] do
      let side := row &&& bit
      let low := row - side
      let mask := (List.range lanes).map fun lane => toString (select lanes bit row lane)
      lines := lines.push s!"pack {reg (stage+1) row} = __builtin_shufflevector({reg stage low}, {reg stage (low+bit)}, {String.intercalate ", " mask});"
  return lines

end Vive.Core.Native.PackedTranspose
