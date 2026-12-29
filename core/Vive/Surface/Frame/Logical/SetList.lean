-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Column
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.Family.Cells

/-! Locate separator positions in complete, whitespace-delimited
    membership sets. A substituted constant is one cell with the
    spacing of its original binding. -/
namespace Vive.Surface.Frame.Logical.SetList

@[inline] def header (ts : Array Token) (i : Nat) : Bool :=
  i > 0 && ts[i]!.text == "[" && (ts[i-1]!.text matches "in" | "::")

/-- A plain cell can span two tokens only when a minus touches its digits. -/
@[inline] def cellHead (ts : Array Token) (i : Nat) : Bool :=
  let t := ts[i]!
  t.text.front.isDigit || Identifier.valid t.unquoted.text true || ts[i+1]?.any t.signsNumber ||
    Family.groupCell t.text || Family.pathCell t.text true

def cell (ts : Array Token) (start i : Nat) : Bool :=
  ts[i-1]!.signsNumber ts[i]! || (cellHead ts i && (i == start+1 || Column.separated ts i))

def close? (ts : Array Token) (start : Nat) : Option Nat :=
  let stop := Calls.through ts.size (cell ts start) (start+1)
  if start+2 < stop && ts[stop]?.any (·.text == "]") then some stop else none

/-- A complete list starts separating its operands two sites after the
    bracket. A signed number keeps its two tokens together. -/
@[inline] def listEnd (ts : Array Token) (i stop : Nat) :=
  let bracket := i-2
  if header ts bracket then max stop ((close? ts bracket).getD 0) else stop

def insert (ts : Array Token) (i stop : Nat) (out : Array Token) : Array Token :=
  if h : i < ts.size then
    let stop := listEnd ts i stop
    let t := ts[i]
    let out := if i < stop && ts[i-1]!.text != "-" then
        let prior := if out.isEmpty then ts.extract 0 i else out
        (prior.push (t.toSite.token ",")).push t
      else if out.isEmpty then out else out.push t
    insert ts (i+1) stop out
  else if out.isEmpty then ts else out
termination_by ts.size-i

def delimit (ts : Array Token) := insert ts 0 0 #[]

end Vive.Surface.Frame.Logical.SetList
