-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Surface.Frame.Logical.Calls

/-! The sole anonymous output may be supplied by the last value at
    the procedure's indentation. Statement calls keep their meaning. -/
namespace Vive.Surface.Frame.Logical
namespace Terminal

def rowStart (ts : Array Token) (i : Nat) : Nat :=
  if i > 0 && Calls.sameLine ts i (i-1) then rowStart ts (i-1) else i
termination_by i
decreasing_by simp_all; omega

/-- Look past the names of a receiver or a qualified operation to
    distinguish a field value from written arguments. -/
def pathEnd (ts : Array Token) (i stop : Nat) : Nat :=
  if i+1 < stop && ts[i]!.text == "." && placeName ts[i+1]!.text then
    pathEnd ts (i+2) stop
  else if live : i < stop ∧ i < ts.size ∧ ts[i]!.text == "[" then
    have next := Template.bracket_bounds ts i 0 live.2.1
    pathEnd ts (Template.bracketEnd ts i 0) stop
  else i
termination_by stop-i
decreasing_by all_goals simp_all; omega

def value (ts : Array Token) (i stop : Nat) : Bool := Id.run do
  let first := ts[i]!.text
  let j := pathEnd ts (i+1) stop
  let receiver := j > i+1 && Calls.adjacent ts (i+1)
  if first == "stop" || Calls.callee ts i stop != i ||
      (Calls.reserved.contains first && !receiver) then return false
  for j in [i:stop] do
    if ["=",":=",";","{","}","=>","->"].contains ts[j]!.text then return false
  if first == "." then return ts[i+1]!.text == "("
  if ["(","!","~","-","::"].contains first then return true
  if !(Calls.atom ts i) then return first == ":" && ts[i+1]!.text == ":"
  if j >= stop then return j == stop
  let op := ts[j]!.text
  if op == "in" || op == "::" then return true
  if op == ":" then return ts[j+1]!.text == ":"
  if op == "<" && (Parser.angleEnd ts (j+1) 1).isSome then return false
  return Parser.power op > 0 && (op != "-" || !Calls.adjacent ts j)

/-- Exclude nested exits and never move the source end marker. -/
def start? (ts : Array Token) : Option Nat := do
  guard (ts.size > 1)
  let stop := ts.size-1
  let i := rowStart ts (stop-1)
  guard (ts[i]!.column == ts[0]!.column && value ts i stop)
  return i

def result (ts : Array Token) := #[ts[0]!.toSite.token "return"] ++ ts

def insert (ts : Array Token) (i : Nat) :=
  ts.extract 0 i ++ result (ts.extract i ts.size)

def mark (ts : Array Token) :=
  match start? ts with
  | none => ts
  | some i => insert ts i

end Terminal
end Vive.Surface.Frame.Logical
