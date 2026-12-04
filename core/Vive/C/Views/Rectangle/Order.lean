-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! A tile's stop is clipped against the remaining dimension.
    Coordinates in a tile run in increasing order. -/
namespace Vive.C.Views.Rectangle

structure Point where
  row : Nat
  col : Nat
  deriving DecidableEq, Repr

inductive Order where
  | column
  | tiled (height width : Nat)
  deriving DecidableEq, Repr

def Order.positive : Order → Bool
  | .column => true
  | .tiled r c => r > 0 && c > 0

def segments (start size step : Nat) : List (List Nat) :=
  if size=0 ∨ step=0 then []
  else
    let next := min size step
    List.range' start next :: segments (start+next) (size-next) step
termination_by size
decreasing_by omega

def cross (rs cs : List Nat) := rs.flatMap fun r => cs.map (Point.mk r)

structure Grid where
  rows : Nat
  cols : Nat
  deriving DecidableEq, Repr

def Grid.bounds (g : Grid) (p : Point) := p.row < g.rows ∧ p.col < g.cols

def Grid.last (g : Grid) := Point.mk (g.rows-1) (g.cols-1)

def Grid.initial (g : Grid) := cross (List.range' 0 g.rows) (List.range' 0 g.cols)

def Grid.schedule (g : Grid) : Order → List Point
  | .column => (List.range' 0 g.cols).flatMap fun c => (List.range' 0 g.rows).map fun r => Point.mk r c
  | .tiled h w => (segments 0 g.rows h).flatMap fun rs => (segments 0 g.cols w).flatMap (cross rs)

end Vive.C.Views.Rectangle
