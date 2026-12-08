-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.ResultRules
import Vive.Surface.Frame.Logical.Inputs

/-! A destination followed by ordered values assigns in the first matching
    branch. Duplicate its spelling inside the branch, so an indexed place
    is resolved and checked after the predicate succeeds. -/
namespace Vive.Surface.Frame.Logical.AssignmentRules

open Terminal (Arm)

def fallback (ts : Array Token) (arm : Arm last) :=
  arm.arrow == arm.start+1 && ts[arm.start]!.text == "_"

/-- A value list starts at the arrow, on the authored row of its operands. -/
def operands (ts : Array Token) (arm : Arm last) :=
  let at_ := ts[arm.arrow]!.toSite
  let data := (ts.extract (arm.arrow+1) last).push (at_.token ";")
  let scope := Arguments.beginning (.results at_.line) data 0
  (Arguments.expand data data.toList 0 #[] scope []).pop

def body (path : String) (ts : Array Token) (braced : Bool) (dst : Array Token) (arm : Arm last) :
    Except String (Array Token) := do
  if braced then
    let store := Layout.Line.update (dst ++ ts.extract (arm.arrow+1) last)
    return store ++ ts.extract last (last+1)
  let e ← Layout.emit path (dst ++ operands ts arm) false
  return e.write #[]

def branch (ts : Array Token) (first : Bool) (arm : Arm last) (store : Array Token) :=
  let at_ := ts[arm.arrow]!.toSite.token
  let other := fallback ts arm
  if first && other then store else
    let prior := if first then #[] else #[ts[arm.start]!.toSite.token "else"]
    let test := if other then prior else prior ++ ResultRules.predicate ts arm
    ((test.push (at_ "{")) ++ store).push (at_ "}")

def endRow (ts : Array Token) (braced : Bool) (i : Nat) :=
  if braced then Calls.through ts.size (fun j => ![";","}"].contains ts[j]!.text) (i+1)
  else Rows.stop ts i ts.size

theorem advances (ts : Array Token) (braced : Bool) (i : Nat) (live : i < ts.size) :
    i < endRow ts braced i := by
  unfold endRow
  split
  · exact Calls.forward _ _ _
  · exact Rows.advance live live

/-- Static expansion delimits each instantiated row at its directive's
    site. The choices continue across those delimiters. -/
def nextRow (ts : Array Token) (braced : Bool) (last : Nat) :=
  if braced then last+1 else Calls.through ts.size (fun i => ["{","}","\n"].contains ts[i]!.text) last

theorem next_forward (ts : Array Token) (braced : Bool) (last : Nat) : last ≤ nextRow ts braced last := by
  unfold nextRow
  split
  · omega
  · exact Calls.forward _ _ _

def arm? (path : String) (ts : Array Token) (braced : Bool)
    (start i last : Nat) (closed : Bool) : Except String (Option (Arm last)) := do
  let head := ts[i]!
  if braced && head.text == "}" then
    if i == start then return ← failAt path head.toSite "S_SYNTAX" "expected an assignment rule"
    return none
  if !braced && head.column != ts[start]!.column then
    return ← failAt path head.toSite "S_SYNTAX" s!"align this assignment rule at column {ts[start]!.column}"
  if closed then return ← failAt path head.toSite "S_SYNTAX" "expected the fallback to be last"
  let some arm := Terminal.selection? ts i last |
    return ← failAt path head.toSite "S_SYNTAX" "expected a predicate and '=>' before the assigned value"
  if let some msg := arm.missing? then return ← failAt path ts[arm.arrow]!.toSite "S_SYNTAX" msg
  if braced && !ts[last]?.any (·.text == ";") then
    return ← failAt path head.toSite "S_SYNTAX" "expected ';' after the assigned value"
  return some arm

/-- Read the homogeneous rows. The caller supplies the extent of the
    indented group. Explicit braces enclose semicolon-terminated rows. -/
def rows (path : String) (ts : Array Token) (braced : Bool) (dst : Array Token)
    (start i : Nat) (closed : Bool) (out : Array Token) : Except String (Nat × Array Token) := do
  if _live : i < ts.size then
    let last := endRow ts braced i
    let some arm ← arm? path ts braced start i last closed | return (i+1,out)
    let store ← body path ts braced dst arm
    let words := branch ts (i == start) arm store
    have _progress : i < nextRow ts braced (endRow ts braced i) :=
      Nat.lt_of_lt_of_le (advances ts braced i _live) (next_forward ts braced last)
    rows path ts braced dst start (nextRow ts braced last) (fallback ts arm) (out ++ words)
  else if braced then failAt path ts.back!.toSite "S_SYNTAX" "expected '}' after assignment rules"
  else return (i,out)
termination_by ts.size-i
decreasing_by omega

/-- A single rule can follow the assignment operator. Leave a local
    function's arrow for the ordinary procedure header reader. -/
def foldedHead? (ts : Array Token) (i last : Nat) : Option Nat := do
  let arrow ← Terminal.delimiter? ts i last
  let eq ← Terminal.delimiter? ts i arrow "="
  guard (!(ts[i]!.text == "let" && Layout.Line.functionBinding ts eq))
  return eq

def headerEnd (line : Array Token) : Nat :=
  let last := endRow line false 0
  if let some eq := foldedHead? line 0 last then eq+1 else last

def indented (path : String) (line : Array Token) : Except String Layout.Emission := do
  let header := headerEnd line
  let start := nextRow line false header
  let (_,written) ← rows path line false (line.extract 0 header) start start false #[]
  return ⟨written,.complete⟩

/-- Visit explicit statement boundaries while the value rows still
    contain their arrows. -/
def walk (path : String) (ts : Array Token) (i copied : Nat) (out : Array Token) :
    Except String (Array Token) := do
  if live : i+1 < ts.size then
    have _step := ResultRules.advances ts true i live
    let last := ResultRules.stop ts true i
    let next := ResultRules.next ts true last
    if ts[last]!.text == "{" && ResultRules.assignmentHead ts i last then
      let (finish,words) ← rows path ts true (ts.extract i last) next next false #[]
      let rest := max next finish
      return ← walk path ts rest rest (out ++ ts.extract copied i ++ words)
    if let some eq := foldedHead? ts i last then
      let start := eq+1
      if let some arm ← arm? path ts true start start last false then
        let store ← body path ts true (ts.extract i start) arm
        let words := branch ts true arm store
        return ← walk path ts next next (out ++ ts.extract copied i ++ words)
    walk path ts next copied out
  else return if copied == 0 then ts else out ++ ts.extract copied ts.size
termination_by ts.size-i
decreasing_by all_goals omega

def braced (path : String) (ts : Array Token) :=
  if ts.any (·.text == "=>") then walk path ts 0 0 #[] else .ok ts

end Vive.Surface.Frame.Logical.AssignmentRules
