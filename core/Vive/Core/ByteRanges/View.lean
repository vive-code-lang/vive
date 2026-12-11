-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Syntax

/-! Host views and the flat 64-bit address comparisons modeled by the C reader. -/
namespace Vive.Core.ByteRanges
open Vive.Memory

/-- Host byte addresses share a flat address space. Lengths count bytes. -/
structure View where
  base : UInt64
  size : UInt64
  mode : Mode

def View.loan (v : View) : Loan := ⟨⟨0, v.base.toNat, v.size.toNat⟩, v.mode⟩

/-- The last byte of a nonempty range must have a representable address. -/
def valid (v : View) : Bool :=
  v.size == 0 || (v.base != 0 && decide (v.size - 1 ≤ 0xffffffffffffffff - v.base))

def View.fits (v : View) : Prop :=
  v.size = 0 ∨ (v.base ≠ 0 ∧ v.base.toNat + v.size.toNat ≤ UInt64.size)

/-- Compare the distance between starts without forming either one-past address. -/
def overlap (a b : View) : Bool :=
  if a.size = 0 ∨ b.size = 0 then false
  else if a.base ≤ b.base then decide (b.base - a.base < a.size)
  else decide (a.base - b.base < b.size)

/-- Inclusive final addresses avoid selecting a subtraction direction for each pair. -/
def overlapLast (a b : View) : Bool :=
  if a.size = 0 ∨ b.size = 0 then false
  else decide (a.base ≤ b.base + (b.size - 1) ∧ b.base ≤ a.base + (a.size - 1))

/-- Once a view has passed validation, its inclusive bounds can be reused in
    every writer pair. A nonempty view cannot begin at address zero. -/
def bounds (v : View) : UInt64 × UInt64 :=
  if v.size = 0 then (0xffffffffffffffff, 0) else (v.base, v.base + (v.size - 1))

def boundsOverlap (a b : View) : Bool :=
  decide ((bounds a).1 ≤ (bounds b).2 ∧ (bounds b).1 ≤ (bounds a).2)

/-- Opening the bounds rejects a wrapped final byte before any pair is tested. -/
def opens (v : View) : Bool :=
  v.size == 0 || (v.base != 0 && decide (v.base ≤ v.base + (v.size - 1)))

/-- The last byte of the second range falls within one unsigned interval starting
    at the first base. If the interval's width overflows, any two valid ranges intersect. -/
def overlapOffset (a b : View) : Bool :=
  if a.size = 0 ∨ b.size = 0 then false else
    let tail := b.size - 1
    let width := a.size + tail
    decide (width < a.size ∨ b.base + tail - a.base < width)

/-- The exported scalar result occupies eight exclusive bytes. -/
def resultAt (base : UInt64) : View := ⟨base, 8, .write⟩

end Vive.Core.ByteRanges
