-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Data

/-!
# The nested shape walk in a row reduction

The outer loop checks forward progress using the previous row
and its observed direction. The inner compressed window checks
the last input column and the successive output element.
All C counter and index operations here use unsigned words.
-/

namespace Vive.C.Views.Region.Matrix

structure Shape where
  input : Window
  maximum : UInt64
  stride : UInt64
  extent : UInt64
  deriving DecidableEq, Repr

def Shape.linear (w : UInt64) : Shape := ⟨.linear w,(-1) / w,w,w⟩

structure Size where
  rows : UInt64
  cols : UInt64
  source : UInt64
  result : UInt64
  deriving Repr

def Shape.columns (t : Shape) (b : Size) (i : UInt64) :=
  if 0 < b.cols then
    let last := b.cols - 1
    t.input.allows last (i*b.cols+last) b.source
  else true

def Shape.store (t : Shape) (b : Size) (i : UInt64) :=
  let offset := i*t.stride
  !(i > t.maximum) && !(offset > b.result || b.result - offset < t.extent)

inductive Progress where
  | first
  | tracked (last : UInt64) (direction : Int)

def Progress.observe (current : UInt64) : Progress → Option Progress
  | .first => some (.tracked current 0)
  | .tracked last direction =>
    let d : Int := (if current > last then 1 else 0) - (if current < last then 1 else 0)
    if d = 0 ∨ (direction ≠ 0 ∧ direction ≠ d) then none else some (.tracked current d)

/-- The counter starts at zero and the bound is exclusive. One
    recursive step visits one row and both of its extent checks. -/
def Shape.walk (t : Shape) (b : Size) (i : UInt64) (trail : Progress) : Nat → Bool
  | 0 => !(i < b.rows)
  | n+1 =>
    if i < b.rows then
      match trail.observe i with
      | none => false
      | some next => t.columns b i && t.store b i && t.walk b (i+1) next n
    else true

def Shape.ready (t : Shape) (b : Size) := t.walk b 0 .first b.rows.toNat

end Vive.C.Views.Region.Matrix
