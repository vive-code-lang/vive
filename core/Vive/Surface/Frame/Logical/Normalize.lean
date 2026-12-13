-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.RecordSyntax
import Vive.Surface.Frame.TypePolicy
import Vive.Surface.Syntax.Bounds

/-! Direct logical signatures supply parentheses and separators at
    the source positions that start or end the corresponding groups. -/
namespace Vive.Surface.Frame.Logical

def bodyMarkers := ["=", "=>"]
def headerEnd := bodyMarkers ++ ["<eof>"]

/-- An explicit mask follows the closing parenthesis of the entry list. -/
def hasMasks (ts : Array Token) (start : Nat) : Bool := Id.run do
  let mut depth := 0
  for i in [start:ts.size] do
    let word := ts[i]!.text
    if word == "(" then depth := depth + 1
    if word == ")" then
      depth := depth - 1
      if depth == 0 then return ts[i+1]?.any (·.text == "ok")
  return false

def nameIndex (tokens : Array Token) :=
  let i := if tokens[0]?.any (·.text == "pub") then 1 else 0
  if tokens[i]?.any (·.text == "policy") then i+2 else i+1

def startsSelector (next : Token) := ["(", "[", "."].contains next.text

def opensInput (first next : Token) := first.text == ".." || startsSelector next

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
  return (removeMarker tokens i (3 + mode.ambient.toNat),some mode,0)

/-- Read an optional body modifier before normalizing the signature. It
    never contributes to the procedure's ABI or call permissions. -/
def arithmeticHeader (path : String) (tokens : Array Token) :
    Except String (Array Token × Option ArithmeticMode × Nat) :=
  let i := argumentStart tokens
  arithmeticAt path (if progressAt tokens i then removeMarker tokens i else tokens) i

namespace Direct

inductive Section where
  | bare | parenthesized | exits
  deriving BEq

structure Group where
  kind : Section := .bare
  names : Bool := false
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

def mode (word : String) := ["edit","val","take","?"].contains word

def separator (g : Group) (prior t next : Token) :=
  let name := Identifier.valid t.text (!g.inputs)
  let complete := g.closed && (name || t.text == "?" || t.text == "..")
  let direct := g.kind == .bare && g.names &&
    (mode t.text || t.text == ".." || t.text == "&" || (name && startsSelector next))
  g.nesting == g.level && t.column > prior.endColumn &&
    ![":","=","&","@",".","|"].contains prior.text && (complete || direct)

def consume (g : Group) (prior t : Token) : Group :=
  let nesting := nesting g.nesting t.text
  if g.kind == .parenthesized && nesting == 0 then {kind := .exits}
  else if nesting != g.level || t.text == "(" then {g with nesting}
  else if [":","=",")","]"].contains t.text || prior.text == ".." || (g.inputs && prior.text == "&") then
    {g with nesting,closed := true}
  else if [",","->","!"].contains t.text then g.restart
  else
    -- A leading `view` keeps an opening in its group. Inside a group
    -- it remains a name, as in `text view pattern`.
    let shared := g.inputs && t.text == "view"
    let starts := !g.closed && ((!mode t.text && !shared) || mode prior.text)
    {g with nesting,names := g.names || starts}

/-- Look past a signed literal or built-in limit. The parameter reader
    checks the value when it reads the group. -/
def afterDefault? (ts : Array Token) (i : Nat) : Option String :=
  let j := i + if ts[i+1]?.any (·.text == "-") then 2 else 1
  if ts[j]?.any (·.text.front.isDigit) then ts[j+1]?.map (·.text)
  else if ts[i+2]?.any (·.text == ".") && ts[i+1]?.any (fun t => (Intrinsic.integer? t.text).isSome)
    then ts[i+4]?.map (·.text)
  else none

def endInputs (word : String) := word == "->" || word == "!"

def inputInitializer (ts : Array Token) (i : Nat) :=
  (afterDefault? ts i).any fun word =>
    endInputs word || [",","?","..","=","=>","<eof>"].contains word || Identifier.valid word

def bodyMarker (ts : Array Token) (i : Nat) (word : String) (results inputs : Bool) :=
  word == "=>" || (word == "=" &&
    if inputs then !inputInitializer ts i
    else !results || !(afterDefault? ts i).any (("!" :: bodyMarkers).contains ·))

/-- Only a marker outside a parenthesized group or subscript can
    introduce an inline body or bind a foreign declaration. -/
def firstMarker? (ts : Array Token) (results inputs : Bool) (i nested : Nat) : Option Nat :=
  if h : i < ts.size then
    let word := ts[i].text
    if nested == 0 && bodyMarker ts i word results inputs then some i
    else firstMarker? ts results (inputs && !(nested == 0 && endInputs word)) (i+1) (nesting nested word)
  else none
termination_by ts.size - i

def completes (g : Group) (ts : Array Token) (i : Nat) (word : String) :=
  g.nesting == 0 && (bodyMarker ts i word (!g.inputs) (g.inputs && (g.names || g.closed)) ||
    (g.inputs && endInputs word) || (word == "ok" && ts[i-1]?.any (·.text == ")")))

def scan (ts : Array Token) (i : Nat) (g : Group) (acc : Array Token) : Array Token × Nat :=
  if h : i+1 < ts.size then
    let t := ts[i]
    if completes g ts i t.text then (acc,i) else
    let prior := ts[i-1]
    let split := separator g prior t ts[i+1]
    let acc := if split then acc.push (t.toSite.token ",") else acc
    let info := consume (if split then g.restart else g) prior t
    scan ts (i+1) info (acc.push t)
  else (acc,i)
termination_by ts.size - i

/-- Add separators to complete typed or defaulted groups. The outer
    parentheses protect input defaults from the inline body marker. -/
def finish (ts : Array Token) (i : Nat) (acc : Array Token) : Array Token :=
  let (out,j) := scan ts i (initial ts i) acc
  out ++ ts.extract j ts.size

end Direct

/-- Parentheses and named signatures delimit their inputs. A direct
    list can have literal defaults before either exit. -/
def bareInputs (ts : Array Token) :=
  let i := if ts[1]?.any (·.text == "(") then 1 else argumentStart ts
  let i := ((siblingAt? ts i).map Prod.snd).getD i
  let i := if progressAt ts i then i+3 else i
  let mode := if ts[i]?.any (·.text == "[") then modeAt? ts i else none
  let i := i + (mode.map fun m => 3 + m.ambient.toNat).getD 0
  ts[i]?.any fun t => !["(",":","=","=>","<eof>"].contains t.text

def bodyMarker? (ts : Array Token) (results := false) :=
  Direct.firstMarker? ts results (bareInputs ts) 0 0

/-- A named type table has only typed groups. Mode words are ordinary names. -/
def declarationGroups (s : Cursor) : Cursor :=
  {s with tokens := Direct.finish s.tokens s.pos (s.tokens.extract 0 s.pos)}

/-- Direct signatures put default-typed parameters next to their modes.
    A type annotation, field selection or named splice completes its
    group. A comma can end a group explicitly before the mode changes. -/
def signaturePlaces (tokens : Array Token) : Array Token :=
  let i := argumentStart tokens
  match tokens[i]? with
  | none => tokens
  | some first =>
    if ["(",":","<eof>"].contains first.text then Direct.finish tokens i (tokens.extract 0 i) else
    let start := (tokens.extract 0 i).push (first.toSite.token "(")
    let (out,j) := Direct.scan tokens i {} start
    Direct.finish tokens j (out.push (tokens[j]!.toSite.token ")"))

end Vive.Surface.Frame.Logical
