-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header

/-! Argument groups in a logical call or constructor. Read cells after
    substitution so an instantiated mode or operator keeps its meaning. -/
namespace Vive.Surface.Frame.Logical
namespace Arguments

abbrev Gaps := Std.HashSet Nat

-- Include private and interpolated names, quoted literals, qualified
-- members and the closing bracket of an index. The cell reader decides
-- how to group them after substitution.
private def cellPart (word : String) :=
  let c := word.front
  c.isAlphanum || c == '_' || c == '"' || c == '#' || c == ':' || c == '{' || c == '}' || c == ']'

/-- Static directives translate the indentation of a whole physical
    row. Locate a gap by its column relative to the row's first token. -/
def gaps (raw ts : Array Token) : Gaps := Id.run do
  let mut sites : Std.HashSet (Nat × Nat) := {}
  let mut base := 0
  let mut depth := 0
  for i in [:raw.size] do
    let t := raw[i]!
    let prev := raw[i-1]!
    if i == 0 || t.line != prev.line then base := t.column
    if t.text == "(" then depth := depth+1
    else if t.text == ")" then depth := depth-1
    else if depth > 0 && prev.text != "," && prev.text != "(" &&
        (t.line != prev.line || prev.column+prev.text.length < t.column) && cellPart t.text && cellPart prev.text then
      sites := sites.insert (t.line,t.column-base)
  let mut out := {}
  if sites.isEmpty then return out
  for i in [:ts.size] do
    let t := ts[i]!
    if i == 0 || t.line != ts[i-1]!.line then base := t.column
    if sites.contains (t.line,t.column-base) then out := out.insert i
  return out

def reserved (word : String) :=
  ["if","in","match","spawn","await","move","edit","take"].contains word

def closes (ts : Array Token) (i : Nat) :=
  ts[i]!.text == "," || (ts[i]!.text == ")" && !ts[i+1]?.any (·.text == ":="))

/-- Use the static row reader for an entire positional group. A named
    argument, mode, range or operator leaves the ordinary reader in charge. -/
def cell : Parse Nat := do
  let pos := (← get).pos
  let t ← peek
  if reserved t.text then syntaxError t "expected a positional cell"
  let value ← Family.value
  discard (referenceFields value)
  return pos

def more (seams : Gaps) : Parse Bool := do
  let s ← get
  return !closes s.tokens s.pos && seams.contains s.pos

def cells (seams : Gaps) : Parse (Array Nat) := Family.series cell (more seams)

inductive Prefix where
  | start | value | head (mode : String) | tail (mode : String)
  | packed (cuts : List Nat)
  deriving Inhabited

structure Scope where
  head : Prefix := .value
  inputs : Bool := false
  selection : Nat := 0
  deriving Inhabited

def beginning (ts : Array Token) (seams : Gaps) (i : Nat) : Prefix :=
  if seams.isEmpty || i+1 >= ts.size || closes ts (i+1) then .start else
  match cells seams {path := "", tokens := ts, pos := i} with
  | .ok xs stop => if xs.size > 1 && closes ts stop.pos then .packed (xs.toList.drop 1) else .start
  | _ => .start

def called (prev : String) :=
  prev != "fn" && (placeName prev || prev == "." || prev == ">" || prev == ">>")

/-- Parentheses on a root in a place declaration or before the source
    of a traversal select fields. Subscript expressions have a fresh scope. -/
def select (ts : Array Token) (i : Nat) (s : Scope) :=
  let t := ts[i]!
  if !s.inputs && (t.text == "for" || t.text == "place") &&
      ts[i+1]?.any (fun next => placeName next.text || next.text == "..") then t.line
  else if s.selection == t.line && !["in",":=",";","then","else"].contains t.text then s.selection
  else 0

def step (p : Prefix) (i : Nat) (word : String) : Prefix × List String :=
  match p with
  | .packed (k::rest) => if k == i then (.packed rest,[","]) else (p,[])
  | .start => if word == "edit" || word == "move" then (.head word,[]) else (.value,[])
  | .head m => if Identifier.valid word then (.tail m,[]) else (.value,[])
  | .tail m =>
    if word == "." then (.head m,[])
    else if Identifier.valid word then (.tail m,[",",m])
    else (.value,[])
  | _ => (.value,[])

def enter (ts : Array Token) (seams : Gaps) (i : Nat) (s : Scope) (outer : List Scope) :
    Scope × List Scope × List String :=
  let word := ts[i]!.text
  let s := {s with selection := select ts i s}
  if word == "(" then
    let call := s.selection == 0 && called ts[i-1]!.text
    let scope := if call then ⟨beginning ts seams (i+1),true,0⟩ else {}
    (scope, {s with head := .value}::outer, [])
  else if word == "[" then ({}, s::outer, [])
  else if word == ")" || word == "]" then (outer.headD {}, outer.drop 1, [])
  else if word == "," && s.inputs then (⟨beginning ts seams (i+1),true,0⟩, outer, [])
  else
    let (p,m) := step s.head i word
    ({s with head := p}, outer, m)

def write (t : Token) (marks : List String) (out : Array Token) : Array Token :=
  match marks with
  | [] => out.push t
  | word::more => write t more (out.push (t.toSite.token word))

def expand (ts : Array Token) (seams : Gaps) (rest : List Token) (i : Nat)
    (out : Array Token) (s : Scope) (outer : List Scope) : Array Token :=
  match rest with
  | [] => out
  | t::more =>
    let next := enter ts seams i s outer
    expand ts seams more (i+1) (write t next.2.2 out) next.1 next.2.1

end Arguments

def markedInputs (raw ts : Array Token) :=
  let seams := Arguments.gaps raw ts
  if !seams.isEmpty || ts.any (fun t => t.text == "edit" || t.text == "move") then
    Arguments.expand ts seams ts.toList 0 (Array.mkEmpty ts.size) {} []
  else ts

end Vive.Surface.Frame.Logical
