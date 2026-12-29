-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.RecordSyntax
import Vive.Surface.Frame.TypePolicy
import Vive.Surface.Syntax.Bounds

/-! Direct logical signatures supply parentheses and separators at
    the source positions that start or end the corresponding groups. -/
namespace Vive.Surface.Frame.Logical

def bodyMarkers := ["<body>", "=>"]
def headerEnd := "=" :: bodyMarkers ++ ["<eof>"]

def bodyMarker? (ts : Array Token) := ts.findIdx? (·.text == "=>")

/-- Position following the closing parenthesis of an entry list. -/
def afterInputs? (ts : Array Token) (start : Nat) : Option Nat := scan start 0
where
  scan (i depth : Nat) :=
    if h : i < ts.size then
      let word := ts[i].text
      if word == ")" then
        if depth ≤ 1 then some (i+1) else scan (i+1) (depth-1)
      else scan (i+1) (if word == "(" then depth+1 else depth)
    else none
  termination_by ts.size-i

def nameIndex (tokens : Array Token) :=
  let i := if tokens[0]?.any (·.text == "pub") then 1 else 0
  if tokens[i]?.any (·.text == "policy") then i+2 else i+1

def startsSelector (next : Token) := ["(", "[", "."].contains next.text

namespace Direct

def depth (before : Nat) (word : String) :=
  if word == "<" then before+1 else if word == ">" then before-1 else if word == ">>" then before-2 else before

def afterTypes (tokens : Array Token) (i nesting : Nat) : Nat :=
  if h : i+1 < tokens.size then
    let more := depth nesting tokens[i].text
    if more == 0 then i+1 else afterTypes tokens (i+1) more
  else i
termination_by tokens.size - i

end Direct

def argumentStart (tokens : Array Token) : Nat :=
  let first := nameIndex tokens + 1
  let i := if tokens[first]?.any (·.text == "<") then Direct.afterTypes tokens first 0 else first
  if tokens[i]?.any (·.text == "cold") then i+1 else i

/-- A private callable can opt in to the same single-sibling scope as a
    private product. The filename here may contain a contiguous hyphen. -/
def siblingAt? (tokens : Array Token) (i : Nat) : Option (String × Nat) := do
  guard (tokens[i]?.any (·.text == "open") && tokens[i+1]?.any (·.text == "in"))
  let mut file := ""
  for k in [i+2:tokens.size] do
    let t := tokens[k]!
    if k > i+2 then
      let prev := tokens[k-1]!
      guard (prev.line == t.line && prev.column+prev.text.length == t.column)
    file := file ++ t.text
    if Source.peerFilename file then return (file,k+1)
  none

def progressAt (tokens : Array Token) (i : Nat) :=
  tokens[i]?.any (·.text == "[") && tokens[i+1]?.any (·.text == "deadlock_free") &&
    tokens[i+2]?.any (·.text == "]")

def removeMarker (tokens : Array Token) (i : Nat) (size := 3) :=
  tokens.extract 0 i ++ tokens.extract (i+size) tokens.size

def modeAt? (tokens : Array Token) (i : Nat) : Option ArithmeticMode :=
  match tokens[i+1]?.map (·.text), tokens[i+2]?.map (·.text) with
  | some mode, some "]" => Source.ArithmeticMode.read? mode
  | some mode, some "ambient" =>
    if tokens[i+3]?.map (·.text) == some "]" then Source.ArithmeticMode.read? mode true else none
  | _,_ => none

def arithmeticAt (path : String) (tokens : Array Token) (i : Nat) :
    Except String (Array Token × Option ArithmeticMode × Nat) := do
  let some marker := tokens[i]? | return (tokens,none,0)
  unless marker.text == "[" do
    let last := tokens[i-1]!
    return (tokens, none, last.endColumn)
  let some mode := modeAt? tokens i | failAt path marker.toSite "S_SYNTAX" "expected [checked], [wrapping] or [trap], optionally with ambient before ]"
  let width := 3 + mode.ambient.toNat
  unless tokens.all (·.lexical) i (i+width) do
    failAt path marker.toSite "S_SYNTAX" "write the arithmetic policy directly here"
  return (removeMarker tokens i width,some mode,0)

namespace Direct

inductive Section where
  | bare | parenthesized | exits
  deriving BEq

structure Group where
  kind : Section := .bare
  names : Bool := false
  afterModifier : Bool := false
  closed : Bool := false
  nesting : Nat := 0

def Group.inputs (g : Group) := g.kind != .exits

def Group.level (g : Group) := if g.kind == .parenthesized then 1 else 0

def Group.restart (g : Group) : Group := {kind := g.kind, nesting := g.level}

def initial (ts : Array Token) (i : Nat) : Group :=
  {kind := if ts[i]?.any (·.text == "(") then .parenthesized else .exits}

def nesting (before : Nat) (word : String) : Nat :=
  if word == "(" || word == "[" then before + 1
  else if word == ")" || word == "]" then before - 1
  else depth before word

def mode (word : String) := ["edit","val","take"].contains word

def modifier (word : String) := ["edit","take","val","view","read"].contains word

@[inline] def startsGroup (g : Group) (prior t next : Token) (template : Bool) :=
  let bare := g.kind == .bare && g.names
  (g.closed || bare) && g.nesting == g.level && (t.line > prior.line || t.column > prior.endColumn) &&
    ![":","=","&","@",".","|","-"].contains prior.text &&
    (t.text == ".." || (bare && (mode t.text || t.text == "&")) ||
      ((g.closed || (!g.afterModifier && startsSelector next)) &&
        (Identifier.valid t.unquoted.text (!g.inputs) || template && t.text.contains '{')))

def separator (g : Group) (prior t next : Token) := startsGroup g prior t next false

def consume (g : Group) (prior t : Token) : Group :=
  let nesting := nesting g.nesting t.text
  if g.kind == .parenthesized && nesting == 0 then {kind := .exits}
  else if nesting != g.level || t.text == "(" then {g with nesting}
  else if [":","=",")","]"].contains t.text || prior.text == ".." || (g.inputs && prior.text == "&") then
    {g with nesting,closed := true}
  else if [",","->","!"].contains t.text then g.restart
  else
    -- Do not insert a comma between a possible mode and its selected
    -- root. The input reader must see both words in `x view row(..)`.
    let names := g.kind == .bare && (g.names || (!g.closed &&
      ((!mode t.text && t.text != "view") || mode prior.text)))
    let afterModifier := names && prior.text != "." && modifier t.text
    {g with nesting,names,afterModifier}

def completes (g : Group) (ts : Array Token) (i : Nat) (word : String) :=
  g.nesting == 0 && (bodyMarkers.contains word || (g.inputs && ["->","!"].contains word) ||
    (word == "ok" && !g.inputs && ts[i+1]?.any (·.text == "(")))

/-- An unchanged prefix stays in the source array until the first insertion. -/
def scan (ts : Array Token) (i : Nat) (g : Group) (acc : Option (Array Token)) : Option (Array Token) × Nat :=
  if h : i+1 < ts.size then
    let t := ts[i]
    if completes g ts i t.text then (acc,i) else
    let prior := ts[i-1]
    let split := separator g prior t ts[i+1]
    let acc := if split then some ((acc.getD (ts.extract 0 i)).push (t.toSite.token ",")) else acc
    let info := consume (if split then g.restart else g) prior t
    scan ts (i+1) info (acc.map (·.push t))
  else (acc,i)
termination_by ts.size - i

/-- Add separators to complete typed or defaulted groups. -/
def finish (ts : Array Token) (i : Nat) (acc : Option (Array Token) := none) : Array Token :=
  let (out,j) := scan ts i (initial ts i) acc
  out.elim ts (· ++ ts.extract j ts.size)

end Direct

/-- A named type table has only typed groups. Mode words are ordinary names. -/
def declarationGroups (s : Cursor) : Cursor :=
  {s with tokens := Direct.finish s.tokens s.pos}

/-- Direct signatures put default-typed parameters next to their modes.
    A type annotation, field selection or named splice completes its
    group. A comma can end a group explicitly before the mode changes. -/
def signaturePlaces (tokens : Array Token) (i := argumentStart tokens) : Array Token :=
  match tokens[i]? with
  | none => tokens
  | some first =>
    if ["(",":","<eof>"].contains first.text then Direct.finish tokens i else
    let start := (tokens.extract 0 i).push (first.toSite.token "(")
    let (out,j) := Direct.scan tokens i {} (some start)
    Direct.finish tokens j (out.map (·.push (tokens[j]!.toSite.token ")")))

end Vive.Surface.Frame.Logical
