-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser

/-! Direct logical signatures supply parentheses and separators at
    the source positions that start or end the corresponding groups. -/
namespace Vive.Surface.Frame.Logical

def nameIndex (tokens : Array Token) := if tokens[0]?.any (fun t => ["private","policy"].contains t.text) then 2 else 1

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

def progressAt (tokens : Array Token) (i : Nat) :=
  tokens[i]?.any (·.text == "[") && tokens[i+1]?.any (·.text == "deadlock_free") &&
    tokens[i+2]?.any (·.text == "]")

def removeMarker (tokens : Array Token) (i : Nat) := tokens.extract 0 i ++ tokens.extract (i+3) tokens.size

def modeAt? (tokens : Array Token) (i : Nat) : Option WordArithmetic :=
  match tokens[i+1]?.map (·.text), tokens[i+2]?.map (·.text) with
  | some "checked", some "]" => some .checked
  | some "wrapping", some "]" => some .wrapping
  | _,_ => none

def arithmeticAt (path : String) (tokens : Array Token) (i : Nat) :
    Except String (Array Token × Option WordArithmetic × Nat) := do
  let some marker := tokens[i]? | return (tokens,none,0)
  unless marker.text == "[" do
    let last := tokens[i-1]!
    return (tokens, none, last.column + last.text.length)
  let some mode := modeAt? tokens i | failAt path marker.toSite "S_SYNTAX" "expected [checked] or [wrapping]"
  return (removeMarker tokens i,some mode,0)

/-- Read an optional body modifier before normalizing the signature. It
    never contributes to the procedure's ABI or call permissions. -/
def arithmeticHeader (path : String) (tokens : Array Token) :
    Except String (Array Token × Option WordArithmetic × Nat) :=
  let i := argumentStart tokens
  arithmeticAt path (if progressAt tokens i then removeMarker tokens i else tokens) i

namespace Direct

structure Group where
  names : Bool := false
  annotation : Bool := false
  nesting : Nat := 0

def mode (word : String) := ["edit","val","take","?"].contains word

def separator (g : Group) (prior t : Token) :=
  g.names && g.nesting == 0 && t.column > prior.column + prior.text.length && prior.text != ":" && prior.text != "&" &&
    (mode t.text || t.text == ".." || (g.annotation && Identifier.valid t.text))

def consume (g : Group) (prior t : Token) : Group :=
  let nesting := depth g.nesting t.text
  if nesting != 0 then {g with nesting}
  else if t.text == ":" then {g with nesting,annotation := true}
  else if t.text == "," then {}
  else
    let starts := !g.annotation && (!mode t.text || mode prior.text)
    {g with nesting,names := g.names || starts}

def completes (g : Group) (word : String) := g.nesting == 0 && ["->","!","="].contains word

def scan (ts : Array Token) (i : Nat) (g : Group) (acc : Array Token) : Array Token × Nat :=
  if h : i+1 < ts.size then
    let t := ts[i]
    if completes g t.text then (acc,i) else
    let prior := ts[i-1]
    let split := separator g prior t
    let acc := if split then acc.push (t.toSite.token ",") else acc
    let info := consume (if split then {} else g) prior t
    scan ts (i+1) info (acc.push t)
  else (acc,i)
termination_by ts.size - i

end Direct

/-- Direct signatures put default-typed parameters next to their modes.
    A new mode or the end of a type annotation starts the next parameter group.
    Commas can end a group explicitly. Normalize once so both source forms use
    the same place, ownership and ABI elaboration. -/
def signaturePlaces (tokens : Array Token) : Array Token :=
  let i := argumentStart tokens
  match tokens[i]? with
  | none => tokens
  | some first =>
    if ["(",":","<eof>"].contains first.text then tokens else
    let start := (tokens.extract 0 i).push (first.toSite.token "(")
    let (out,j) := Direct.scan tokens i {} start
    (out.push (tokens[j]!.toSite.token ")")) ++ tokens.extract j tokens.size

end Vive.Surface.Frame.Logical
