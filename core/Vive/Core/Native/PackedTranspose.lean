-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.Native.PackedTranspose

def column (levels row : Nat) :=
  (List.range levels).foldl (fun index b => 2*index + ((row >>> b) &&& 1)) 0

def select (lanes bit row lane : Nat) :=
  let group := lane / (2*bit) * bit + lane % bit
  let half := if row &&& bit == 0 then 0 else lanes / 2
  group + half + (if lane &&& bit == 0 then 0 else lanes)

private abbrev Selection := Nat → Nat → Nat → Nat

/-- A butterfly stage pairs registers whose indices differ in one bit. -/
private def pair (bit row : Nat) :=
  let first := row - (row &&& bit)
  (first, first + bit)

private def origin (lanes : Nat) (pick : Selection) : Nat → Nat → Nat → Nat × Nat
  | 0, row, lane => (row,lane)
  | stage+1, row, lane =>
    let bit := 2^stage
    let pos := pick bit row lane
    let (x,y) := pair bit row
    origin lanes pick stage (if pos < lanes then x else y) (pos % lanes)

private def shuffles (rows lanes : Nat) (pick : Selection)
    (reg : Nat → Nat → String) (ty : String) : Array String := Id.run do
  let mut lines := #[]
  for stage in [:Nat.log2 rows] do
    let bit := 2^stage
    for row in [:rows] do
      let (x,y) := pair bit row
      let mask := (List.range lanes).map fun lane => toString (pick bit row lane)
      lines := lines.push s!"{ty} {reg (stage+1) row} = __builtin_shufflevector({reg stage x}, {reg stage y}, {String.intercalate ", " mask});"
  return lines

/-- The source position in each emitted pack, for all used square tiles. -/
theorem ordered_columns : [1,2,3].all (fun depth =>
    let n := 2^depth
    (List.range n).all (fun j => (List.range n).all
      (fun i => origin n (select n) depth (column depth j) i == (i,j)))) = true := by
  decide

/-- Zip groups of 1, 2, 4, … lanes across pairs of rows. Each stage moves one
    axis bit into the lane index. The final registers are in bit-reversed column order. -/
def zip (lanes : Nat) (reg : Nat → Nat → String) : Array String :=
  shuffles lanes lanes (select lanes) reg "pack"

def recordLanes := 16

/-- In descending order for selecting the largest fitting group. -/
def recordWidths := [recordLanes, 8, 4]

/-- If a pack contains fewer records than columns, split each record in half
    before unzipping pairs. This keeps neighboring fields together through
    the first stage and lets the native compiler work on smaller blocks. -/
private def firstBlock (cols : Nat) :=
  if cols * cols > recordLanes then cols / 2 else 1

private def splitBlock (cols bit row lane : Nat) :=
  let step := if bit == 1 then firstBlock cols else 1
  let half := if row &&& bit == 0 then 0 else step
  lane + lane / step * step + half

/-- The first split moves the chosen column bit to bit zero of the register. -/
def fieldRegister (cols field : Nat) :=
  let step := firstBlock cols
  if step == 1 then field else field % step * 2 + field / step

/-- A deinterleaved vector contains one column of the source records in order. -/
theorem ordered_fields : recordWidths.all (fun lanes => [1,2,3].all (fun depth =>
    let cols := 2^depth
    (List.range cols).all (fun f => (List.range lanes).all fun i =>
      let (r,j) := origin lanes (splitBlock cols) depth (fieldRegister cols f) i
      r*lanes+j == i*cols+f))) = true := by
  decide

/-- Each stage moves one column bit out of the lane index. -/
def unzipFields (cols lanes : Nat) (reg : Nat → Nat → String) (ty : String) : Array String :=
  shuffles cols lanes (splitBlock cols) reg ty

end Vive.Core.Native.PackedTranspose
