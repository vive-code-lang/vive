-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Transpose
import Vive.Core.Optimize.Loops.Affine.TileMeasurements

namespace Vive.Core.Loops.Affine

/-- Measured cost per output element of a full tile, in common units for
    each element size. Calibration is independent of procedure names. -/
structure TileRate where
  elementBytes : Nat
  width : Nat
  cost : Nat
  fringe : Option (Bool × Bool) := none
  deriving Inhabited

/-- The portable CPU profile reserves part of L1 for this nest. These quantities
    affect the schedule price only. Dependence and overflow proofs use the region. -/
structure TileTarget where
  vectorBytes : Nat := 16
  lineBytes : Nat := 64
  availableBytes : Nat := 16 * 1024
  vectorRegisters : Nat := 16
  transposeRates : List TileRate := []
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

/-- The downstream compiler can simplify each tile stop independently when
    the dimension is an exact multiple. Dynamic bounds retain the analytic
    estimate unless the caller supplies a rate for arbitrary edges. -/
private def Region.fringe? (r : Region) (width : Nat) : Option (Bool × Bool) := do
  return ((← literalCount r.rows) % width != 0, (← literalCount r.columns) % width != 0)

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

/-- Evaluate the scalar and subvector shapes, full vectors, cache-line
    multiples and a known short dimension. All use the same dependence
    certificate. Only their physical working sets and tails differ. -/
def Region.tilePrices (r : Region) (kind : Kind) (t : TileTarget := {}) : List (Nat × Nat) := Id.run do
  unless kind == .tile || kind == .strip do return [(1,0)]
  let elem := max 1 <| r.stages.foldl (fun w s => s.accesses.foldl (fun n a => max n a.width) w) 0
  let bound := if kind == .strip then r.caps.columns else
    [r.caps.rows,r.caps.columns].reduceOption.foldl (fun m n => some ((m.map (min n)).getD n)) none
  let fit := fun n => max 1 <| bound.elim n (min n)
  let line := max 1 (t.lineBytes / elem)
  let vector := max 1 (t.vectorBytes / elem)
  let lanes := (List.range (vector.log2+1)).map fun k => 2^k
  let widths := (lanes ++ [vector,line/2,line,line*2] ++ bound.toList.filter (· ≤ line*2)).map fit
  if kind == .tile then
    if let some element := r.transposeElement? then
      let measured := t.transposeRates.filterMap fun rate =>
        if rate.elementBytes == element && widths.contains rate.width &&
            (rate.fringe.isNone || rate.fringe == r.fringe? rate.width) then
          some (rate.width, rate.cost)
        else none
      unless measured.isEmpty do return measured
  return widths.eraseDups.map fun width => (width,priceTile r kind t width)

def Region.tileWidth (r : Region) (kind : Kind) (t : TileTarget := {}) : Nat :=
  let costs := r.tilePrices kind t
  (costs.foldl (fun best next =>
    if next.2 < best.2 || (next.2 == best.2 && next.1 < best.1) then next else best) costs.head!).1

def Plan.forTarget (p : Plan proc) (t : TileTarget) : Plan proc :=
  p.withBlock (max 1 (p.toRegion.tileWidth p.kind t)) (by omega)

private def calibratedTarget (price : Nat → Nat → Nat) : TileTarget :=
  let edges := [(false,false),(true,false),(false,true),(true,true)]
  let rates := tileMeasurements.flatMap fun (bytes,w,byEdge) =>
    (edges.zip byEdge).map fun (edge,arm,x86) => ⟨bytes,w,price arm x86,some edge⟩
  {transposeRates := rates}

private def armTarget := calibratedTarget fun arm _ => arm
private def x86Target := calibratedTarget fun _ x86 => x86
def portableTarget := calibratedTarget max

structure NativeTiles where
  arm : Nat
  x86 : Nat
  wordPairs : Option WordPairs
  deriving Inhabited

/-- The deployment compiler selects among qualified physical lowerings.
    Forced geometry and explicit width profiles use ordinary point tiles. -/
def Plan.nativeTiles (p : Plan proc) : Option NativeTiles := do
  guard (p.kind == .tile)
  let copy ← p.toRegion.transpose?
  let rows ← literalCount p.rows
  let cols ← literalCount p.columns
  let packed := p.wordPairs? copy rows cols
  return ⟨p.toRegion.tileWidth p.kind armTarget,
    if packed.isSome then 2 else p.toRegion.tileWidth p.kind x86Target, packed⟩

end Vive.Core.Loops.Affine
