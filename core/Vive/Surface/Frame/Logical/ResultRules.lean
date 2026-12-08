-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Terminal

/-! A conditional result spells an ordinary successful return. In an
    indented body, static expansion has already placed each row in its
    actual block. In a braced body each statement ends at a semicolon. -/
namespace Vive.Surface.Frame.Logical.ResultRules

open Terminal (Arm)

def boundary (ts : Array Token) (start i : Nat) :=
  let t := ts[i]!.text
  t == "{" || t == "}" || t == ";" ||
    (t == ":" && i == start+1 && placeName ts[start]!.text && !ts[i+1]?.any (·.text == ":"))

def stop (ts : Array Token) (braced : Bool) (start : Nat) :=
  if braced then Calls.through (ts.size-1) (fun i => !boundary ts start i) start
  else Calls.through (ts.size-1) (Calls.sameLine ts start) (start+1)

def next (ts : Array Token) (braced : Bool) (last : Nat) :=
  if braced then min (ts.size-1) (last+1) else last

theorem advances (ts : Array Token) (braced : Bool) (i : Nat) (h : i+1 < ts.size) :
    i < next ts braced (stop ts braced i) := by
  unfold next stop
  cases braced
  · exact Calls.forward _ _ _
  · have := Calls.forward (ts.size-1) (fun j => !boundary ts i j) i
    simp only [↓reduceIte]
    omega

/-- An assignment ending at the line boundary introduces ordered value rows. -/
def assignmentHead (ts : Array Token) (start last : Nat) :=
  start+1 < last && ts[last-1]!.text == "=" && !Layout.Line.updates.contains ts[last-2]!.text

/-- Remember the indentation of active match arms. Their own child
    rows can return a value, just like a loop or a procedure body. -/
def arms (ts : Array Token) (start last : Nat) (levels : List Nat) :=
  let head := ts[start]!
  let parents := levels.dropWhile (· > head.column)
  let column := ts[last]!.column
  if (head.text == "match" || assignmentHead ts start last) && column > head.column then column :: parents else parents

def rule? (ts : Array Token) (braced : Bool) (levels : List Nat) (start last : Nat) : Option (Arm last) := do
  if braced then
    guard (ts[last]!.text == ";" && ts[start]!.text != "case")
  else
    guard (levels.head? != some ts[start]!.column)
  Terminal.selection? ts (if braced then start else Calls.inlineStart ts start last) last

/-- A tested frame call normally groups its written operands after
    the leading "if". The rule introduces that keyword at this point. -/
def predicate (ts : Array Token) (arm : Arm last) :=
  let test := #[ts[arm.start]!.toSite.token "if"] ++ ts.extract arm.start arm.arrow
  if (Calls.tested? test 0).isSome then (placeCalls (test.push (ts[arm.arrow]!.toSite.token "<eof>"))).pop
  else test

def write (ts : Array Token) (braced : Bool) (arm : Arm last) :=
  let at_ := ts[arm.start]!.toSite.token
  let test := predicate ts arm
  let test := if braced then test.push (at_ "{") else test
  let payload := test.push (ts[arm.arrow]!.toSite.token "return") ++ ts.extract (arm.arrow+1) last
  if braced then (payload.push ts[last]!).push (at_ "}") else payload

def row (path : String) (ts : Array Token) (braced : Bool) (levels : List Nat)
    (start last : Nat) : Except String (Option (Nat × Array Token)) := do
  let some arm := rule? ts braced levels start last | return none
  if let some msg := arm.missing? then return ← failAt path ts[arm.arrow]!.toSite "S_SYNTAX" msg
  return some (arm.start, write ts braced arm)

def walk (path : String) (ts : Array Token) (braced : Bool) (levels : List Nat)
    (start copied : Nat) (out : Array Token) : Except String (Array Token) := do
  if live : start+1 < ts.size then
    have _progress := advances ts braced start live
    let last := stop ts braced start
    let levels := if braced then [] else arms ts start last levels
    let after := next ts braced last
    match ← row path ts braced levels start last with
    | none => walk path ts braced levels after copied out
    | some (head,replaced) =>
      walk path ts braced levels after after (out ++ ts.extract copied head ++ replaced)
  else return if copied == 0 then ts else out ++ ts.extract copied ts.size
termination_by ts.size-start
decreasing_by all_goals omega

def expand (path : String) (ts : Array Token) (braced := false) :=
  if ts.any (·.text == "=>") then walk path ts braced [] 0 0 #[] else .ok ts

end Vive.Surface.Frame.Logical.ResultRules
