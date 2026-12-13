-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Surface.Column
import Vive.Surface.Frame.Family.Cells

/-! Positional groups in logical calls, constructors and results. Read cells after
    substitution so an instantiated mode or operator keeps its meaning. -/
namespace Vive.Surface.Frame.Logical
namespace Arguments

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
  c.isAlphanum || c == '_' || c == '`' || c == '"' || c == '#' || c == ':' || c == '{' || c == '}' || c == ']' || word == ".."

/-- The site moves with its physical row under static expansion and
    keeps the width of its authored spelling. -/
def seam (ts : Array Token) (i : Nat) :=
  let t := ts[i]!
  let prev := ts[i-1]!
  (t.line != prev.line || Column.separated ts i) && cellPart t.text && cellPart prev.text

/-- Inspect only possible gaps in calls and results. A single marked
    operand ending at a separator needs no expansion. -/
def active (ts : Array Token) (i depth := 0) (results := false) : Bool :=
  if h : i < ts.size then
    let t := ts[i]
    let prev := ts[i-1]
    let marked := transferWord prev.text
    let results := results && (depth != 0 || t.line == prev.line)
    if marked && !ts[i+1]?.any (fun next => next.text == "," || next.text == ")") then true
    else if t.text == "(" then active ts (i+1) (depth+1) results
    else if t.text == ")" then active ts (i+1) (depth-1) results
    else if depth == 0 && resultHead ts i then active ts (i+1) depth true
    else if !marked && (depth != 0 || (results && !resultHead ts (i-1))) && seam ts i then true
    else active ts (i+1) depth results
  else false
termination_by ts.size - i

abbrev reserved := Column.reserved

inductive Group where
  | arguments
  | results (line : Nat)
  deriving Inhabited

-- A static expression can end at the slice boundary before an EOF is appended.
def Group.closed (g : Group) (ts : Array Token) (i : Nat) :=
  ts[i]?.all fun t => t.text == "," ||
    match g with
    | .arguments => t.text == ")" && !ts[i+1]?.any (·.text == ":=")
    | .results line => t.line != line || [";","<dedent>","\n","<eof>","else"].contains t.text ||
        (t.text == "or" && ts[i+1]?.any (·.text == "return"))

def placeWord (word : String) := placeName word || word.front == '`'

/-- Logical places use contextual names. The static row grammar supplies
    literal cells, code values and indices. -/
def payload : Parse Unit := do
  let t ← peek
  if reserved t.text then syntaxError t "expected a positional cell"
  if placeWord t.text then
    discard take
    discard (Family.qualified (← dottedFields identifier t.text) false)
  else
    discard (referenceFields (← Family.value))

def Group.named (g : Group) (ts : Array Token) (i : Nat) :=
  (g matches .arguments) && operandLabelAt ts i && ts[i]?.any (fun t => Identifier.valid t.operandName.unquoted.text)

/-- The ordinary range reader keeps `.. item` together. A following
    `name:` starts an override, so its preceding range is bare. -/
def cell (g : Group) : Parse Nat := do
  let s ← get
  if (← peek).text == ".." then
    if g.named s.tokens (s.pos+1) then discard take
    else discard Parser.argument
  else
    if g.named s.tokens s.pos then discard Parser.operandLabel
    payload
  return s.pos

def more (group : Group) : Parse Bool := do
  let s ← get
  return !group.closed s.tokens s.pos && seam s.tokens s.pos

def cells (group : Group) : Parse (Array Nat) := Family.series (cell group) (more group)

inductive Access where
  | edit | move
  deriving Inhabited

def Access.spelling : Access → String
  | .edit => "edit"
  | .move => "move"

/-- A cell can start a new argument and inherit its group's access mode. -/
inductive Separator where
  | none | comma | inherit (mode : Access)
  deriving Inhabited

inductive Prefix where
  | start | value | head (mode : Access) | tail (mode : Access)
  | packed (cuts : List Nat)
  deriving Inhabited

structure Scope where
  head : Prefix := .value
  group? : Option Group := none
  selection : Nat := 0
  deriving Inhabited

def beginning (group : Group) (ts : Array Token) (i : Nat) : Scope :=
  let head := if group matches .arguments then Prefix.start else .value
  let scope := {head, group? := some group : Scope}
  if group.closed ts (i+1) then scope else
  if transferWord ts[i]!.text && !group.named ts i then scope else
  match cells group {path := "", tokens := ts, pos := i} with
  | .ok xs stop =>
    if xs.size > 1 && group.closed ts stop.pos then {scope with head := .packed (xs.toList.drop 1)}
    else scope
  | _ => scope

def called (prev : String) :=
  prev != "fn" && (placeWord prev || prev == "." || prev == ">" || prev == ">>")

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

def step (p : Prefix) (ts : Array Token) (i : Nat) (word : String) : Prefix × Separator :=
  match p with
  | .packed (k::rest) => if k == i then (.packed rest,.comma) else (p,.none)
  | .start =>
    if word == "edit" then (.head .edit,.none)
    else if word == "move" then (.head .move,.none)
    else (.value,.none)
  | .head m => if placeWord word then (.tail m,.none) else (.value,.none)
  | .tail m =>
    if word == "." then (.head m,.none)
    else if placeWord word && seam ts i then (.tail m,.inherit m)
    else (.value,.none)
  | _ => (.value,.none)

/-- A closing delimiter resumes the enclosing list on its new physical
    line, where a comma can start another run of positional results. -/
def Scope.resume (s : Scope) (line : Nat) :=
  if let some (.results before) := s.group? then
    if line == before then s else {s with group? := some (.results line)}
  else s

def enter (ts : Array Token) (i : Nat) (s : Scope) (outer : List Scope) :
    Scope × List Scope × Separator :=
  let word := ts[i]!.text
  let s := current ts i s
  if word == "(" then
    let call := s.selection == 0 && called ts[i-1]!.text
    let scope := if call then beginning .arguments ts (i+1) else {}
    (scope, {s with head := .value}::outer, .none)
  else if word == "[" then ({}, s::outer, .none)
  else if word == ")" || word == "]" then ((outer.headD {}).resume ts[i]!.line, outer.drop 1, .none)
  else if let some group := start? ts i s outer.isEmpty then (beginning group ts (i+1), outer, .none)
  else
    let (p,m) := step s.head ts i word
    ({s with head := p}, outer, m)

def write (t : Token) (before : Separator) (out : Array Token) : Array Token :=
  let marks := match before with
    | .none => out
    | .comma => out.push (t.toSite.token ",")
    | .inherit mode => (out.push (t.toSite.token ",")).push (t.toSite.token mode.spelling)
  marks.push t

def expand (ts : Array Token) (rest : List Token) (i : Nat)
    (out : Array Token) (s : Scope) (outer : List Scope) : Array Token :=
  match rest with
  | [] => out
  | t::more =>
    let next := enter ts i s outer
    expand ts more (i+1) (write t next.2.2 out) next.1 next.2.1

end Arguments

def markedInputs (ts : Array Token) :=
  if Arguments.active ts then
    Arguments.expand ts ts.toList 0 (Array.mkEmpty ts.size) {} []
  else ts

end Vive.Surface.Frame.Logical
