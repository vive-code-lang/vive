-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Column
import Vive.Surface.Frame.Logical.Calls

/-! Locate separator positions in complete, whitespace-delimited
    membership sets before static substitution changes token widths. -/
namespace Vive.Surface.Frame.Logical.SetList

def header (ts : Array Token) (i : Nat) : Bool :=
  i > 0 && ts[i]!.text == "[" && (ts[i-1]!.text matches "in" | "::")

private def negative (sign number : Token) : Bool :=
  sign.text == "-" && sign.line == number.line && sign.endColumn == number.column && number.text.front.isDigit

def cell (ts : Array Token) (start i : Nat) : Bool :=
  let t := ts[i]!
  let prev := ts[i-1]!
  let head := Identifier.valid t.unquoted.text true || t.text.front.isDigit || ts[i+1]?.any (negative t)
  negative prev t || (head && (i == start+1 || Column.separated ts i))

def close? (ts : Array Token) (start : Nat) : Option Nat :=
  let stop := Calls.through ts.size (cell ts start) (start+1)
  if start+2 < stop && ts[stop]?.any (·.text == "]") then some stop else none

/-- A static collection uses its own cell grammar. -/
def collectionIndex (ts : Array Token) (i previous : Nat) :=
  if Calls.loopHead ts[i]! ts[i+1]? then Calls.afterBinderAt ts i + 1 else previous

def collect (ts : Array Token) (i collection : Nat) (acc : List Nat) :=
  if i != collection && header ts i then
    if let some stop := close? ts i then
      (List.range' (i+2) (stop-(i+2))).filter (fun j => ts[j-1]!.text != "-") ++ acc
    else acc
  else acc

def positions (ts : Array Token) (i collection : Nat) (acc : List Nat) : List Nat :=
  if h : i < ts.size then
    let next := collectionIndex ts i collection
    positions ts (i+1) next (collect ts i next acc)
  else acc
termination_by ts.size-i

def commas (ts : Array Token) : Std.HashSet Nat := .ofList (positions ts 0 0 [])

end Vive.Surface.Frame.Logical.SetList
