-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Schedule

namespace Vive.Core.Loops.Affine

/-- The portable CPU profile reserves part of L1 for this nest. These quantities
    affect the schedule price only. Dependence and overflow proofs use the region. -/
structure TileTarget where
  vectorBytes : Nat := 16
  lineBytes : Nat := 64
  availableBytes : Nat := 16 * 1024
  vectorRegisters : Nat := 16
  deriving Inhabited

private def ceilDiv (n d : Nat) := (n + d - 1) / d

/-- A tile can touch only the lines in its bounding box, those in each row,
    those in each column, or one line span per point. Use the tightest estimate. -/
private def lines (a : Access) (rows cols line : Nat) :=
  let dy := a.address.row * ((rows-1) / a.address.rowDivisor)
  let dx := a.address.column * ((cols-1) / a.address.columnDivisor)
  min (ceilDiv (dy+dx+a.width) line) <| min (rows * ceilDiv (dx+a.width) line) <|
    min (cols * ceilDiv (dy+a.width) line) (rows*cols*ceilDiv a.width line)

def Region.lineTransfers (r : Region) (rows cols : Nat) (t : TileTarget := {}) : Nat :=
  r.stages.foldl (fun n s => s.accesses.foldl (fun m a => m + lines a rows cols t.lineBytes) n) 0

private def literalCount : Arg → Option Nat
  | .lit n => some n.toNat
  | _ => none

/-- Compare complete tiles in fixed-point units per useful iteration. An exact
    dimension charges the partial final tile. An unknown dimension uses the
    marginal cost of a full tile. A tile exceeding the working-set allowance
    pays for the overflow traffic on each reuse. -/
private def priceTile (r : Region) (kind : Kind) (t : TileTarget) (width : Nat) : Nat :=
  let rows := if kind == .strip then 1 else width
  let cols := width
  let traffic := r.lineTransfers rows cols t
  let overflow := traffic - t.availableBytes / t.lineBytes
  -- For a change of contiguous coordinate the emitter has a single level of
  -- blocking. Keeping a transposed tile in registers avoids a spill/reload
  -- pass. Ordinary ordered strips need only a streaming vector.
  let bytes := r.stages.foldl (fun w s => s.accesses.foldl (fun n a => max n a.width) w) 0
  let spill := if kind == .tile then ceilDiv (rows*cols*bytes - t.vectorRegisters*t.vectorBytes) t.vectorBytes else 0
  let work := 1 + rows + traffic + overflow * min rows cols + 2*spill
  let cost := 65536 * work
  let average := fun (n : Option Nat) (group : Nat) (amount : Nat) =>
    n.elim (amount / group) fun n => amount * ceilDiv n group / max 1 n
  average (literalCount r.columns) cols <|
    average (if kind == .strip then none else literalCount r.rows) rows cost

def Region.tileWidth (r : Region) (kind : Kind) (t : TileTarget := {}) : Nat := Id.run do
  unless kind == .tile || kind == .strip do return 1
  let elem := max 1 <| r.stages.foldl (fun w s => s.accesses.foldl (fun n a => max n a.width) w) 0
  let bound := if kind == .strip then r.caps.columns else
    [r.caps.rows,r.caps.columns].reduceOption.foldl (fun m n => some ((m.map (min n)).getD n)) none
  let fit := fun n => max 1 <| bound.elim n (min n)
  let line := max 1 (t.lineBytes / elem)
  let vector := max 1 (t.vectorBytes / elem)
  let candidates := ([1,vector,line/2,line,line*2] ++ bound.toList.filter (· ≤ line*2)).map fit
  let mut best := 1
  let mut price := priceTile r kind t best
  for width in candidates.eraseDups do
    let next := priceTile r kind t width
    if next < price || (next == price && width < best) then
      best := width
      price := next
  return best

end Vive.Core.Loops.Affine
