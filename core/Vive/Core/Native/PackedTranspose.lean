-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.Native.PackedTranspose

def column (levels row : Nat) :=
  (List.range levels).foldl (fun index b => 2*index + ((row >>> b) &&& 1)) 0

def select (lanes bit row lane : Nat) :=
  let group := lane / (2*bit) * bit + lane % bit
  let half := if row &&& bit == 0 then 0 else lanes / 2
  group + half + (if lane &&& bit == 0 then 0 else lanes)

abbrev Selection := Nat → Nat → Nat → Nat

/-- A butterfly stage pairs registers whose indices differ in one bit. -/
def pair (bit row : Nat) :=
  let first := row - (row &&& bit)
  (first, first + bit)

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

/-- Zip groups of 1, 2, 4, … lanes across pairs of rows. Each stage moves one
    axis bit into the lane index. The final registers are in bit-reversed column order. -/
def zip (lanes : Nat) (reg : Nat → Nat → String) : Array String :=
  shuffles lanes lanes (select lanes) reg "pack"

def recordLanes := 16
def tileLanes := 4

/-- Keep neighboring fields together through the first shuffle when
    a whole square would exceed the logical group. -/
def defaultBlock (cols : Nat) :=
  if cols * cols > recordLanes then cols / 2 else 1

def smallerBlocks (cols lanes : Nat) : List Nat :=
  if cols > lanes then [] else
  (List.range (defaultBlock cols)).filter fun k => k != 0 && k &&& (k - 1) == 0

/-- Group adjacent columns only while a group has uniform byte order.
    A mixed layout has such a split if the two masks are disjoint copies
    shifted by one block. Otherwise deinterleave individual lanes. -/
def firstBlock (cols lanes little big : Nat) : Nat :=
  let ordinary := defaultBlock cols
  if cols > lanes || little == 0 || big == 0 then ordinary else
  if little &&& big != 0 then 1 else
  ((ordinary :: smallerBlocks cols lanes).find? fun k =>
    little <<< k == big || big <<< k == little).getD 1

/-- Once each half of a record fills a pack, the two halves are
    independent squares. Transpose each by exchanging one bit of
    the row with the matching bit of the lane. -/
def splitBlock (cols lanes block bit row lane : Nat) :=
  let packs := cols / lanes
  if packs > 1 && bit >= packs then
    let side := lane &&& (bit / packs)
    lane - side + (row &&& bit) / packs + (if side == 0 then 0 else lanes)
  else
    let step := if bit == 1 then block else 1
    let half := if row &&& bit == 0 then 0 else step
    lane + lane / step * step + half

/-- The first split moves the chosen column bit to bit zero of the register. -/
def fieldRegister (block field : Nat) :=
  field - field % (2 * block) + field % block * 2 + field / block % 2

/-- Each stage moves one column bit out of the lane index. -/
def unzipFields (cols lanes block : Nat) (reg : Nat → Nat → String) (ty : String) : Array String :=
  shuffles cols lanes (splitBlock cols lanes block) reg ty

end Vive.Core.Native.PackedTranspose
