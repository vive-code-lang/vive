-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.Logical.ColumnTest

/-! The sole anonymous output may be supplied by the last value at
    the procedure's indentation. Calls are resolved against their signatures. -/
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
    have := Template.bracket_bounds ts i 0 live.2.1
    pathEnd ts (Template.bracketEnd ts i 0) stop
  else i
termination_by stop-i
decreasing_by all_goals simp_all; omega

def value (ts : Array Token) (i stop : Nat) (clause := false) (call := false) : Bool := Id.run do
  let first := ts[i]!.text
  let j := pathEnd ts (i+1) stop
  let receiver := j > i+1 && Calls.adjacent ts (i+1)
  if !clause && (first == "stop" || Calls.callee ts i stop != i ||
      (Calls.reserved.contains first && !receiver)) then return false
  for j in [i:stop] do
    if ["=",":=",";","{","}","=>","->"].contains ts[j]!.text then return false
  if clause && first == "try" then return true
  if first == "." then return ts[i+1]!.text == "("
  if ["(","!","~","-","::"].contains first then return true
  if !(Calls.atom ts i) then return first == ":" && ts[i+1]!.text == ":"
  if j >= stop then return j == stop
  let op := ts[j]!.text
  if op == "in" || op == "::" then return true
  if op == ":" then return ts[j+1]!.text == ":"
  if op == "(" then return clause || call || (ColumnTest.start? ts i).isSome
  if op == "<" && (Parser.angleEnd ts (j+1) 1).isSome then return clause || call
  return Parser.power op > 0 && (op != "-" || !Calls.adjacent ts j)

/-- An outermost final statement is followed by the closing brace
    and the end marker. Return the end of its operand phrase. -/
def outerStop? (ts : Array Token) : Option Nat := do
  let i := ts.size-3
  guard (ts[i]?.any (·.text == ";") && ts[i+1]?.any (·.text == "}"))
  return i

def valueRow (ts : Array Token) (start stop : Nat) :=
  start < stop && Calls.sameLine ts start (stop-1) && value ts start stop (call := true)

/-- Arrows in arguments belong to the call itself. -/
def delimiter? (ts : Array Token) (start stop : Nat) : Option Nat := Id.run do
  let mut depth := 0
  for i in [start:stop] do
    let text := ts[i]!.text
    if depth == 0 && text == "=>" then return some i
    if text == "(" || text == "[" then depth := depth + 1
    else if text == ")" || text == "]" then depth := depth - 1
  return none

structure Arm (stop : Nat) where
  start : Nat
  arrow : Nat
  inside : start ≤ arrow ∧ arrow < stop

def Arm.missing? (a : Arm stop) : Option String :=
  if a.start == a.arrow then some "expected a predicate before '=>'"
  else if a.arrow+1 == stop then some "expected a selected value after '=>'"
  else none

def preceding? (ts : Array Token) (stop : Nat) : Option (Arm stop) := do
  guard (stop > 0)
  let start := rowStart ts (stop-1)
  guard (ts[start]!.column == ts[0]!.column)
  let arrow ← delimiter? ts start stop
  if bounds : start ≤ arrow ∧ arrow < stop then
    guard (start == arrow || value ts start arrow true)
    return ⟨start,arrow,bounds⟩
  else none

/-- Emit contiguous rules in source order. The final row supplies the
    value when all predicates are false. -/
def rules (path : String) (ts : Array Token) (stop : Nat) : Except String (Array Token) := do
  match preceding? ts stop with
  | none => return ts.extract 0 stop
  | some arm =>
    if let some msg := arm.missing? then return ← failAt path ts[arm.arrow]!.toSite "S_SYNTAX" msg
    let prior ← rules path ts arm.start
    let condition := prior.push (ts[arm.start]!.toSite.token "if") ++ ts.extract arm.start arm.arrow
    return condition.push (ts[arm.arrow]!.toSite.token "return") ++ ts.extract (arm.arrow+1) stop
termination_by stop
decreasing_by have := arm.inside; omega

def finalValue (ts : Array Token) (start stop : Nat) :=
  value ts start stop (preceding? ts start).isSome

/-- Exclude nested exits and never move the source end marker. -/
def start? (ts : Array Token) : Option Nat := do
  guard (ts.size > 1)
  let stop := ts.size-1
  let i := rowStart ts (stop-1)
  guard (ts[i]!.column == ts[0]!.column && finalValue ts i stop)
  return i

def result (ts : Array Token) := #[ts[0]!.toSite.token "return"] ++ ts

def mark (path : String) (ts : Array Token) : Except String (Array Token) := do
  if let some arm := preceding? ts (ts.size-1) then
    return ← failAt path ts[arm.arrow]!.toSite "S_SYNTAX"
      (arm.missing?.getD "expected a final fallback value after the last rule")
  let some i := start? ts | return ts
  return (← rules path ts i) ++ result (ts.extract i ts.size)

end Terminal
end Vive.Surface.Frame.Logical
