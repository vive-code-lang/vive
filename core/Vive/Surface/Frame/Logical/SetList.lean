-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls

/-! Locate separator positions in complete, whitespace-delimited
    membership sets before static substitution changes token widths. -/
namespace Vive.Surface.Frame.Logical.SetList

def header (ts : Array Token) (i : Nat) : Bool :=
  let text := fun j => ts[i-j]!.text
  i ≥ 1 && text 0 == "[" && (text 1 == "in" ||
    (i ≥ 3 && text 1 == ":" && text 2 == ":" &&
      (text 3 == "in" || (i ≥ 4 && Identifier.valid (text 3) && text 4 == "in"))))

private def negative (sign number : Token) : Bool :=
  sign.text == "-" && sign.endColumn == number.column && number.text.front.isDigit

def cell (ts : Array Token) (start i : Nat) : Bool :=
  let t := ts[i]!
  let prev := ts[i-1]!
  let head := Identifier.valid t.text || t.text.front.isDigit || ts[i+1]?.any (negative t)
  t.line == ts[start]!.line && (negative prev t || (head && (i == start+1 || prev.endColumn < t.column)))

def close? (ts : Array Token) (start : Nat) : Option Nat :=
  let stop := Calls.through ts.size (cell ts start) (start+1)
  if start+2 < stop && ts[stop]?.any (fun t => t.line == ts[start]!.line && t.text == "]") then some stop else none

/-- A static collection uses its own cell grammar. -/
def collectionLine (ts : Array Token) (i previous : Nat) :=
  if Calls.loopHead ts[i]! ts[i+1]? then ts[i]!.line else previous

def collect (ts : Array Token) (i row : Nat) (acc : List Nat) :=
  if ts[i]!.line != row && header ts i then
    if let some stop := close? ts i then
      (List.range' (i+2) (stop-(i+2))).filter (fun j => ts[j-1]!.text != "-") ++ acc
    else acc
  else acc

def positions (ts : Array Token) (i collection : Nat) (acc : List Nat) : List Nat :=
  if h : i < ts.size then
    let row := collectionLine ts i collection
    positions ts (i+1) row (collect ts i row acc)
  else acc
termination_by ts.size-i

def commas (ts : Array Token) : Std.HashSet Nat := .ofList (positions ts 0 0 [])

end Vive.Surface.Frame.Logical.SetList
