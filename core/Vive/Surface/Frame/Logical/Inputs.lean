-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header

/-! Positional groups in logical calls, constructors and results. Read cells after
    substitution so an instantiated mode or operator keeps its meaning. -/
namespace Vive.Surface.Frame.Logical
namespace Arguments

abbrev Gaps := Std.HashSet Nat

def resultHead (ts : Array Token) (i : Nat) :=
  match ts[i]!.text with
  | "=" | ":=" => true
  | "return" | "fail" =>
    i == 0 || ts[i-1]!.line != ts[i]!.line || ![".","on"].contains ts[i-1]!.text
  | _ => false

-- Include private and interpolated names, quoted literals, qualified
-- members and the closing bracket of an index. The cell reader decides
-- how to group them after substitution.
private def cellPart (word : String) :=
  let c := word.front
  c.isAlphanum || c == '_' || c == '"' || c == '#' || c == ':' || c == '{' || c == '}' || c == ']' || word == ".."

/-- Static directives translate the indentation of a whole physical
    row. Locate a gap by its column relative to the row's first token. -/
def gaps (raw ts : Array Token) : Gaps := Id.run do
  let mut sites : Std.HashSet (Nat × Nat) := {}
  let mut base := 0
  let mut depth := 0
  let mut row := 0
  for i in [:raw.size] do
    let t := raw[i]!
    let prev := raw[i-1]!
    if i == 0 || t.line != prev.line then base := t.column
    if depth == 0 && resultHead raw i then row := t.line
    if t.text == "(" then depth := depth+1
    else if t.text == ")" then depth := depth-1
    else if (depth > 0 || (row == t.line && !resultHead raw (i-1))) && prev.text != "," && prev.text != "(" &&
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

inductive Group where
  | arguments
  | results (line : Nat)
  deriving Inhabited

def Group.closed (g : Group) (ts : Array Token) (i : Nat) :=
  ts[i]?.any fun t => t.text == "," ||
    match g with
    | .arguments => t.text == ")" && !ts[i+1]?.any (·.text == ":=")
    | .results line => t.line != line || [";","}","\n","<eof>","else"].contains t.text ||
        (t.text == "or" && ts[i+1]?.any (·.text == "return"))

/-- Simple payloads use the static row reader. -/
def payload : Parse Unit := do
  let t ← peek
  if reserved t.text then syntaxError t "expected a positional cell"
  let value ← Family.value
  discard (referenceFields value)

def Group.named (g : Group) (ts : Array Token) (i : Nat) :=
  (g matches .arguments) && ts[i+1]?.any (·.text == ":") && !ts[i+2]?.any (·.text == ":") &&
    ts[i]?.any (fun t => Identifier.valid t.text)

/-- The ordinary range reader keeps `.. item` together. A following
    `name:` starts an override, so its preceding range is bare. -/
def cell (g : Group) : Parse Nat := do
  let s ← get
  if (← peek).text == ".." then
    if g.named s.tokens (s.pos+1) then discard take
    else discard (Parser.argument true)
  else
    if g.named s.tokens s.pos then
      discard take
      discard take
    payload
  return s.pos

def more (seams : Gaps) (group : Group) : Parse Bool := do
  let s ← get
  return !group.closed s.tokens s.pos && seams.contains s.pos

def cells (seams : Gaps) (group : Group) : Parse (Array Nat) := Family.series (cell group) (more seams group)

inductive Prefix where
  | start | value | head (mode : String) | tail (mode : String)
  | packed (cuts : List Nat)
  deriving Inhabited

structure Scope where
  head : Prefix := .value
  group? : Option Group := none
  selection : Nat := 0
  deriving Inhabited

def beginning (group : Group) (ts : Array Token) (seams : Gaps) (i : Nat) : Scope :=
  let head := if group matches .arguments then Prefix.start else .value
  let scope := {head, group? := some group : Scope}
  if seams.isEmpty || i+1 >= ts.size || group.closed ts (i+1) then scope else
  match cells seams group {path := "", tokens := ts, pos := i} with
  | .ok xs stop =>
    if xs.size > 1 && group.closed ts stop.pos then {scope with head := .packed (xs.toList.drop 1)}
    else scope
  | _ => scope

def called (prev : String) :=
  prev != "fn" && (placeName prev || prev == "." || prev == ">" || prev == ">>")

/-- Parentheses on a root in a place declaration or before the source
    of a traversal select fields. Subscript expressions have a fresh scope. -/
def select (ts : Array Token) (i : Nat) (s : Scope) :=
  let t := ts[i]!
  if !(s.group? matches some .arguments) && (t.text == "for" || t.text == "place") &&
      ts[i+1]?.any (fun next => placeName next.text || next.text == "..") then t.line
  else if s.selection == t.line && !["in",":=",";","then","else"].contains t.text then s.selection
  else 0

/-- A result list ends with its logical statement. A nested call or
    index pushes a fresh scope before it can see a comma. -/
def current (ts : Array Token) (i : Nat) (s : Scope) : Scope :=
  let t := ts[i]!
  let selection := select ts i s
  if let some (.results line) := s.group? then
    if t.line != line || t.text == ";" then {selection} else {s with selection}
  else {s with selection}

def start? (ts : Array Token) (i : Nat) (s : Scope) (top : Bool) : Option Group :=
  if ts[i]!.text == "," then s.group?
  else if top && s.selection == 0 && resultHead ts i then some (.results ts[i]!.line)
  else none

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
  let s := current ts i s
  if word == "(" then
    let call := s.selection == 0 && called ts[i-1]!.text
    let scope := if call then beginning .arguments ts seams (i+1) else {}
    (scope, {s with head := .value}::outer, [])
  else if word == "[" then ({}, s::outer, [])
  else if word == ")" || word == "]" then (outer.headD {}, outer.drop 1, [])
  else if let some group := start? ts i s outer.isEmpty then (beginning group ts seams (i+1), outer, [])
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
