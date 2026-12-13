-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Frame.Family.Template
import Vive.Surface.Frame.Logical.Layout.Line
import Vive.Surface.Frame.Logical.Rows
import Vive.Surface.Frame.Operands.Words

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
  "break","continue","yield","unpack!","split","parallel","scope","await","foreground"]

/-- The callee follows any explicit invocation policy. -/
def callee (ts : Array Token) (start limit : Nat) :=
  let name := ts[start]!.text
  let policy := if name == "permit" && ts[start+1]!.text == "[" then
      through limit (beforeClose ts) start + 1
    else if name == "isolated" then start+1 else start
  if policy < limit && ts[policy]!.text == "invoke" then policy+1 else start

/-- Tokens introduced at the same site, such as a default family and
    its first colon, belong to the same whitespace-delimited operand. -/
def adjacent (ts : Array Token) (i : Nat) :=
  let prev := ts[i-1]!
  let col := ts[i]!.column
  col == prev.column || col == prev.endColumn

def selector (ts : Array Token) (i : Nat) := adjacent ts i && ts[i]!.text != "("
/-- Braces belonging to an adjacent name interpolation travel with
    the operand until row substitution joins their spelling. Inside a
    logical segment, a physical line break is inside parentheses. -/
def attached (ts : Array Token) (i : Nat) :=
  (adjacent ts i || !sameLine ts (i-1) i) && match ts[i]!.text with
    | "{" => Template.hole ts i
    | "}" => i ≥ 2 && Template.hole ts (i-2)
    | text => !["?","->",";",":="].contains text

def symbol (ts : Array Token) (i : Nat) :=
  placeName ts[i]!.text || ts[i]!.text.front == '`' || Template.hole ts i

def atom (ts : Array Token) (i : Nat) :=
  let word := ts[i]!.text
  symbol ts i || word.front.isDigit || word == ".." || word == "::" || Core.ByteLiterals.quoted word ||
    (word == "&" && i+1 < ts.size && adjacent ts (i+1) && symbol ts (i+1))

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
  reserved.contains ts[start]!.text || (viewInitializer? ts start).isSome || recordUpdate ts start limit ||
    (ts[start]!.text == "edit" && placeName ts[start+1]!.text && (ts.extract start limit).any (·.text == "as"))

def first? (ts : Array Token) (start limit : Nat) : Option Nat := do
  let head := callee ts start limit
  guard (head < limit && symbol ts head)
  guard (ts[head]!.text != "parallel" && (head != start || !reservedHead ts start limit))
  let i := through limit (selector ts) (head+1)
  guard (i < limit)
  let word := ts[i]!.text
  guard (!suffix word && !["in","then"].contains word)
  return i

/-- A transfer mode and its operand form one argument, including in
    a call without parentheses. Explicit commas always separate them. -/
def attachedOperand (ts : Array Token) (call : Bool) (i j : Nat) :=
  attached ts j || (call && transferWord ts[j-1]!.text &&
    (j == i+1 || ts[j-2]!.text == ":") && !suffix ts[j]!.text &&
    (transferOperand ts[j]!.text || Template.hole ts j))

/-- Collect maximal attached tokens starting at each argument head.
    The first unconsumed token, if present, starts the continuation. -/
def arguments (ts : Array Token) (limit i : Nat) (out : Array Token) (call := true) : Option (Nat × Array Token) :=
  if i < limit then
    let head := ts[i]!
    if call && suffix head.text then some (i,out)
    else if atom ts i then
      let j := through limit (attachedOperand ts call i) (i+1)
      let out := if out.isEmpty then out else out.push (head.toSite.token ",")
      arguments ts limit j (out ++ ts.extract i j) call
    else none
  else some (i,out)
termination_by limit-i
decreasing_by have := forward limit (attachedOperand ts call i) (i+1); omega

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
  guard (!(viewInitializer? ts start).isSome)
  let stop := through limit (namePart ts) start
  guard (start+1 < stop && stop < limit && ["=",":="].contains ts[stop]!.text)
  return stop

def group? (ts : Array Token) (start limit : Nat) : Option Group := do
  if let some stop := destinationEnd? ts start limit then return ⟨start,stop,false⟩
  return ⟨← first? ts start limit,limit,true⟩

structure Insert extends Group where
  stop : Nat
  args : Array Token

/-- Find the operation in an outcome test before reading its operands. -/
def testHead? (ts : Array Token) (i : Nat) : Option Nat := do
  let head := if ts[i]!.text == "else" then i+1 else i
  guard (["if","while","until"].contains ts[head]!.text)
  let marker := if ts[head+1]!.text == "!" then head+2 else head+1
  guard (ts[marker]!.text == "try")
  let op := marker+1
  guard (op < ts.size && ts[op]!.text != "in")
  return op

/-- A written parenthesized test needs no inserted delimiters. -/
def tested? (ts : Array Token) (i : Nat) : Option Nat := do
  let op ← testHead? ts i
  let first ← first? ts op ts.size
  guard (sameLine ts i first && atom ts first)
  return op

/-- An inline transfer or statement begins a new segment. Tokens
    attached to an operand, including a template hole, stay in it. -/
def beforeTransfer (ts : Array Token) (j : Nat) :=
  !("then" :: Layout.Line.transfers).contains ts[j]!.text || attached ts j

def segmentEnd (ts : Array Token) (i : Nat) :=
  let last := Rows.stop ts i
  if (tested? ts i).isSome then through last (beforeTransfer ts) (i+1)
  else last

theorem segment_progress (live : i+1 < ts.size) : i < segmentEnd ts i := by
  unfold segmentEnd
  dsimp only
  split
  · exact forward _ _ _
  · exact Rows.advance (by omega) (by omega)

def segmentStart? (ts : Array Token) (i : Nat) :=
  if ts[i]!.text == "then" && i != 0 && sameLine ts (i-1) i then some (i+1)
  else tested? ts i

/-- Find an inline operation before static substitution so its operands
    retain their authored spacing and sites. -/
def inlineStart (ts : Array Token) (i limit : Nat) : Nat :=
  if ts[i]!.text == "if" || ts[i]!.text == "else" then
    match Layout.inlineStatement? (ts.extract i limit) false with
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

/-- Copy unchanged intervals only when an insertion is needed. -/
def walk (ts : Array Token) (i copied : Nat) (out : Array Token) : Array Token :=
  if i+1 < ts.size then
    if literal ts i then
      walk ts (Template.bracketEnd ts i 0) copied out
    else
      let j := segmentEnd ts i
      let next := match inspect ts i j with
        | none => (copied,out)
        | some ins => (ins.stop,ins.write ts copied out)
      walk ts j next.1 next.2
  else if copied == 0 then ts else out ++ ts.extract copied ts.size
termination_by ts.size-i
decreasing_by
  · have := Template.bracket_bounds ts i 0 (by omega); omega
  all_goals have := segment_progress (ts:=ts) (i:=i) (by omega); omega

end Calls

/-- Normalize statement operands before the ordinary call binder
    interprets modes, fresh results and the failure continuation. -/
def placeCalls (tokens : Array Token) := Calls.walk tokens 0 0 #[]

end Vive.Surface.Frame.Logical
