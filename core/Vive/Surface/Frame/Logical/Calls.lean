-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Frame.Family.Template
import Vive.Surface.Frame.Logical.Layout.Line

/-! Delimit whitespace-separated names and operands of a logical statement before
    expanding static rows. Selectors, windows and generic arguments
    stay attached to the authored operand at their original sites. -/
namespace Vive.Surface.Frame.Logical
namespace Calls

/-- Skip the longest accepted run before the exclusive limit. -/
@[specialize] def through (limit : Nat) (take : Nat → Bool) (i : Nat) : Nat :=
  if i < limit && take i then through limit take (i+1) else i
termination_by limit-i
decreasing_by simp_all; omega

theorem forward (limit : Nat) (take : Nat → Bool) (i : Nat) : i ≤ through limit take i := by
  rw [through]
  split
  · exact Nat.le_trans (Nat.le_succ i) (forward limit take (i+1))
  · exact Nat.le_refl _
termination_by limit-i
decreasing_by simp_all; omega

@[inline] def loopHead (head : Token) (next : Option Token) :=
  head.text == "static" && (next.any (·.text == "for") || next.any (·.text == "expand"))

@[inline] def literalSource (marker source : Option Token) :=
  marker.any (·.text == "in") && source.any (·.text == "[")

def afterBinder (rest : List Token) :=
  let tail := rest.drop 2
  if rest[1]?.any (fun (t : Token) => t.text == "(") then
    (tail.dropWhile (·.text != ")")).drop 1
  else tail.dropWhile (·.text != "in")

/-- The declaration source follows the plain binders or the closing tuple
    delimiter. Only a bracketed source can continue over physical rows. -/
def literalHeader (head : Token) (rest : List Token) :=
  loopHead head rest[0]? &&
    let tail := afterBinder rest
    literalSource tail[0]? tail[1]?

def afterBinderAt (ts : Array Token) (i : Nat) :=
  if ts[i+2]?.any (fun (t : Token) => t.text == "(") then
    through ts.size (fun j => ts[j]!.text != ")") (i+3) + 1
  else through ts.size (fun j => ts[j]!.text != "in") (i+3)

def literal (ts : Array Token) (i : Nat) :=
  loopHead ts[i]! ts[i+1]? &&
    let j := afterBinderAt ts i
    literalSource ts[j]? ts[j+1]?

def beforeClose (ts : Array Token) (i : Nat) := ts[i]!.text != "]"
def sameLine (ts : Array Token) (i j : Nat) := ts[j]!.line == ts[i]!.line

def reserved := ["let","using","place","if","else","while","for","with","guard","on","return","fail",
  "goto","static","expand","read","write","drop","clear","match","case","retry","repeat","until",
  "break","continue","yield","unpack!","split","parallel"]

/-- The callee follows any explicit invocation policy. -/
def callee (ts : Array Token) (start limit : Nat) :=
  let name := ts[start]!.text
  if name == "permit" && ts[start+1]!.text == "[" then
    let i := through limit (beforeClose ts) start + 1
    if i < limit && ts[i]!.text == "invoke" then i+1 else i
  else if name == "invoke" || name == "isolated" then start+1 else start

/-- Tokens introduced at the same site, such as a default family and
    its first colon, belong to the same whitespace-delimited operand. -/
def adjacent (ts : Array Token) (i : Nat) :=
  let prev := ts[i-1]!
  let col := ts[i]!.column
  col == prev.column || col == prev.column + prev.text.length

def selector (ts : Array Token) (i : Nat) := adjacent ts i && ts[i]!.text != "("
/-- Braces belonging to an adjacent name interpolation travel with
    the operand until row substitution joins their spelling. -/
def attached (ts : Array Token) (i : Nat) :=
  adjacent ts i && match ts[i]!.text with
    | "{" => Template.hole ts i
    | "}" => i ≥ 2 && Template.hole ts (i-2)
    | text => !["?","->",";"].contains text

def symbol (ts : Array Token) (i : Nat) := placeName ts[i]!.text || Template.hole ts i

def atom (ts : Array Token) (i : Nat) :=
  let word := ts[i]!.text
  symbol ts i || word.front.isDigit || word == ".." || word == "::" || word.startsWith "\""

def suffix (word : String) := ["?","else","->","either","or"].contains word

/-- Preserve the written argument list after a `set` receiver. Outside
    subscripts, a separate operand starts the ordinary Core instruction. -/
def recordUpdate (ts : Array Token) (start limit : Nat) : Bool := Id.run do
  unless ts[start]!.text == "set" && start+1 < limit && symbol ts (start+1) do return false
  let mut depth := 0
  for j in [start+2:limit] do
    let t := ts[j]!.text
    if depth == 0 then
      if t == "(" then return true
      if t == ";" || (t != "." && t != "[" && ts[j-1]!.text != "." && !adjacent ts j) then return false
    if t == "[" then depth := depth+1
    else if t == "]" then depth := depth-1
  return false

def reservedHead (ts : Array Token) (start limit : Nat) :=
  reserved.contains ts[start]!.text || recordUpdate ts start limit

def first? (ts : Array Token) (start limit : Nat) : Option Nat := do
  let head := callee ts start limit
  guard (head < limit && symbol ts head)
  guard (head != start || !reservedHead ts start limit)
  let i := through limit (selector ts) (head+1)
  guard (i < limit)
  let word := ts[i]!.text
  guard (!suffix word && !["in","then"].contains word)
  return i

/-- Collect maximal attached tokens starting at each argument head.
    The first unconsumed token, if present, starts the continuation. -/
def arguments (ts : Array Token) (limit i : Nat) (out : Array Token) (call := true) : Option (Nat × Array Token) :=
  if i < limit then
    let head := ts[i]!
    if call && suffix head.text then some (i,out)
    else if atom ts i then
      let j := through limit (attached ts) (i+1)
      let out := if out.isEmpty then out else out.push (head.toSite.token ",")
      arguments ts limit j (out ++ ts.extract i j) call
    else none
  else some (i,out)
termination_by limit-i
decreasing_by have := forward limit (attached ts) (i+1); omega

structure Group where
  first : Nat
  limit : Nat
  call : Bool

/-- A group in an assignment contains simple names. Template holes
    can contribute part or all of one name in a static row. -/
def namePart (ts : Array Token) (i : Nat) :=
  symbol ts i || (ts[i]!.text == "}" && i ≥ 2 && Template.hole ts (i-2))

/-- Keep the original statement when its first name is a keyword. -/
def destinationEnd? (ts : Array Token) (start limit : Nat) : Option Nat := do
  guard (symbol ts start && !reserved.contains ts[start]!.text)
  let stop := through limit (namePart ts) start
  guard (start+1 < stop && stop < limit && ["=",":="].contains ts[stop]!.text)
  return stop

def group? (ts : Array Token) (start limit : Nat) : Option Group := do
  if let some stop := destinationEnd? ts start limit then return ⟨start,stop,false⟩
  return ⟨← first? ts start limit,limit,true⟩

structure Insert extends Group where
  stop : Nat
  args : Array Token

/-- A tested call can use the same space-delimited frame as a statement.
    A written parenthesized call needs no insertion in the condition. -/
def tested? (ts : Array Token) (i : Nat) : Option Nat := do
  let head := if ts[i]!.text == "else" then i+1 else i
  guard (["if","while","until"].contains ts[head]!.text)
  let marker := if ts[head+1]!.text == "!" then head+2 else head+1
  guard (ts[marker]!.text == "try")
  let op := marker+1
  guard (op < ts.size && ts[op]!.text != "in")
  let first ← first? ts op ts.size
  guard (sameLine ts i first && atom ts first)
  return op

/-- An inline transfer or statement begins a new segment. Tokens
    attached to an operand, including a template hole, stay in it. -/
def inSegment (ts : Array Token) (i : Nat) (test : Bool) (j : Nat) :=
  sameLine ts i j && (!test || !("then" :: Layout.Line.transfers).contains ts[j]!.text || attached ts j)

abbrev segment (ts : Array Token) (i : Nat) :=
  inSegment ts i (tested? ts i).isSome

def segmentStart? (ts : Array Token) (i : Nat) :=
  if ts[i]!.text == "then" && i != 0 && sameLine ts (i-1) i then some (i+1)
  else tested? ts i

/-- Find an inline operation before static substitution so its operands
    retain their authored spacing and sites. -/
def inlineStart (ts : Array Token) (i limit : Nat) : Nat :=
  if ts[i]!.text == "if" || ts[i]!.text == "else" then
    match Layout.thenStatement? (ts.extract i limit) false with
    | some pos => i+pos+1
    | none => i
  else i

def statement (ts : Array Token) (i limit : Nat) : Nat :=
  if let some k := segmentStart? ts i then
    if i < k && k < limit then k else inlineStart ts i limit
  else inlineStart ts i limit

def inspect (ts : Array Token) (i limit : Nat) : Option Insert := do
  let group ← group? ts (statement ts i limit) limit
  let (stop,args) ← arguments ts group.limit group.first #[] group.call
  return ⟨group,stop,args⟩

def Insert.write (ins : Insert) (ts : Array Token) (copied : Nat) (out : Array Token) :=
  let out := out ++ ts.extract copied ins.first
  if ins.call then
    let out := out.push (ts[ins.first]!.toSite.token "(") ++ ins.args
    out.push (ts[ins.stop-1]!.toSite.token ")")
  else out ++ ins.args

/-- The delimiter inserted by `write` occupies the site of the first
    operand. Only written parentheses can introduce a receiver call. -/
def writtenArguments (opening next : Token) :=
  opening.text == "(" && (opening.line != next.line || opening.column != next.column)

/-- Copy unchanged intervals only when an insertion is needed. -/
def walk (ts : Array Token) (i copied : Nat) (out : Array Token) : Array Token :=
  if i+1 < ts.size then
    if literal ts i then
      walk ts (Template.bracketEnd ts i 0) copied out
    else
      let j := through (ts.size-1) (segment ts i) (i+1)
      match inspect ts i j with
      | none => walk ts j copied out
      | some ins => walk ts j ins.stop (ins.write ts copied out)
  else if copied == 0 then ts else out ++ ts.extract copied ts.size
termination_by ts.size-i
decreasing_by
  · have := Template.bracket_bounds ts i 0 (by omega); omega
  all_goals have := forward (ts.size-1) (segment ts i) (i+1); omega

end Calls

/-- Normalize statement operands before the ordinary call binder
    interprets modes, fresh results and the failure continuation. -/
def placeCalls (tokens : Array Token) := Calls.walk tokens 0 0 #[]

namespace Arguments

/-- A comma starts a new group. A dot continues the current place.
    Index expressions and nested calls have their own delimiter scope. -/
inductive Prefix where
  | start | value | head (mode : String) | tail (mode : String)
  deriving Inhabited

structure Scope where
  head : Prefix := .value
  inputs : Bool := false
  deriving Inhabited

def step (context : Scope) (word : String) : Prefix × Option String :=
  if word == "," && context.inputs then (.start,none) else
  match context.head with
  | .start => if word == "edit" || word == "move" then (.head word,none) else (.value,none)
  | .head m => if Identifier.valid word then (.tail m,none) else (.value,none)
  | .tail m =>
    if word == "." then (.head m,none)
    else if Identifier.valid word then (.tail m,some m)
    else (.value,none)
  | .value => (.value,none)

def enter (prev word : String) (s : Scope) (outer : List Scope) : Scope × List Scope × Option String :=
  if word == "(" then
    let call := prev != "fn" && (Identifier.valid prev || prev == "." || prev == ">" || prev == ">>")
    (if call then ⟨.start,true⟩ else {}, {s with head := .value}::outer, none)
  else if word == "[" then ({}, s::outer, none)
  else if word == ")" || word == "]" then (outer.headD {}, outer.drop 1, none)
  else
    let (p,m) := step s word
    ({s with head := p}, outer, m)

def write (t : Token) (mode : Option String) (out : Array Token) : Array Token :=
  match mode with
  | none => out.push t
  | some m => ((out.push (t.toSite.token ",")).push (t.toSite.token m)).push t

def expand (ts : List Token) (out : Array Token) (prev : String) (s : Scope)
    (outer : List Scope) : Array Token :=
  match ts with
  | [] => out
  | t::rest =>
    let next := enter prev t.text s outer
    expand rest (write t next.2.2 out) t.text next.1 next.2.1

end Arguments

/-- Only logical bodies have marked groups. The expression reader and the
    checker each receive one explicit access mode per actual place. -/
def markedInputs (ts : Array Token) :=
  if ts.any (fun t => t.text == "edit" || t.text == "move") then
    Arguments.expand ts.toList (Array.mkEmpty ts.size) "" {} []
  else ts

end Vive.Surface.Frame.Logical
