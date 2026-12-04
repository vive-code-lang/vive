-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Cursor of the two nested C loops over a tiled one-dimensional
    range. Entering the next strip resets the inner column to the
    preceding stop. The final stop is the whole column count. -/
namespace Vive.C.Views.Tiling

structure Span where
  width : UInt64
  start : UInt64
  stop : UInt64
  deriving Repr, DecidableEq

def enter (width columns start : UInt64) : Span :=
  ⟨width,start,if columns-start < width then columns else start+width⟩

def Span.next (s : Span) (col columns : UInt64) :=
  if col+1 < s.stop then (col+1,s)
  else (s.stop,enter s.width columns s.stop)

def active (s : Option Span) (col columns : UInt64) : Bool :=
  match s with
  | none => col < columns
  | some span => span.start < columns && col < span.stop

def advance (s : Option Span) (col columns : UInt64) :=
  match s with
  | none => (col+1,none)
  | some span =>
    let (p,next) := span.next col columns
    (p,some next)

end Vive.C.Views.Tiling
