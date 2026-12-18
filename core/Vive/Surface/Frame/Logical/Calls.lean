-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Frame.Family.Template
import Vive.Surface.Frame.Logical.Layout.Line
import Vive.Surface.Frame.Logical.Normalize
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

/-- After an ordinal comma, in a tuple or inside a braced binder, "in" names a column. -/
@[inline] def nameFollows (prev : Token) :=
  prev.text matches "," | "(" | "{"

def beforeClose (ts : Array Token) (i : Nat) := ts[i]!.text != "]"
def sameLine (ts : Array Token) (i j : Nat) := ts[j]!.line == ts[i]!.line

def reserved : Std.HashSet String := .ofList ["let","using","place","if","else","while","for","with","guard","on","return","fail",
  "goto","static","expand","read","write","drop","clear","match","case","retry","repeat","until",
  "break","continue","yield","unpack!","parallel","scope","await","foreground"]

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

/-- Braces belonging to an adjacent name interpolation travel with
    the operand until row substitution joins their spelling. Inside a
    logical segment, a physical line break is inside parentheses. -/
def attached (ts : Array Token) (i : Nat) :=
  (adjacent ts i || !sameLine ts (i-1) i) && match ts[i]!.text with
    | "{" => Template.hole ts i
    | "}" => i ≥ 2 && Template.hole ts (i-2)
    | text => !["?","->",";",":=","="].contains text

def symbol (ts : Array Token) (i : Nat) :=
  Template.namePart placeWord ts[i]! || Template.hole ts i

/-- A group in an assignment contains simple names. Template holes
    can contribute part or all of one name in a static row. -/
def namePart (ts : Array Token) (i : Nat) :=
  symbol ts i || (ts[i]!.text == "}" && i ≥ 2 && Template.hole ts (i-2))

/-- A type list attached to an operation name belongs to the target.
    Internal spaces and parentheses don't start an argument. -/
def invokedTypes? (ts : Array Token) (head limit : Nat) : Option (Nat × Nat) := do
  let member := fun i => adjacent ts i && (ts[i]!.text == "." || namePart ts i)
  let opener := through limit member (head+1)
  guard (opener < limit && ts[opener]!.text == "<" && adjacent ts opener)
  return (opener,Direct.afterTypes ts opener 0)

def selector (ts : Array Token) (types : Option (Nat × Nat)) (i : Nat) :=
  types.any (fun span => i < span.2) || (adjacent ts i && ts[i]!.text != "(")

def atom (ts : Array Token) (i : Nat) :=
  let word := ts[i]!.text
  symbol ts i || word.front.isDigit || word == ".." || word == "::" || Core.ByteLiterals.quoted word ||
    (word == "&" && i+1 < ts.size && adjacent ts (i+1) && symbol ts (i+1))

def suffix (word : String) := ["?","else","->","either","or"].contains word

/-- Preserve the written argument list after a `set` receiver. Outside
    subscripts, a separate operand starts the ordinary Core instruction. -/
private def hasFields (ts : Array Token) (start limit : Nat) : Bool := Id.run do
  unless start+1 < limit && symbol ts (start+1) do return false
  let mut depth := 0
  for j in [start+2:limit] do
    let t := ts[j]!.text
    if depth == 0 then
      if t == "(" then return true
      if t == ";" || (t != "." && t != "[" && ts[j-1]!.text != "." && !adjacent ts j) then return false
    if t == "[" then depth := depth+1
    else if t == "]" then depth := depth-1
  return false

@[inline] def recordUpdate (ts : Array Token) (start limit : Nat) :=
  ts[start]!.text == "set" && hasFields ts start limit

def nameHead (ts : Array Token) (i : Nat) :=
  symbol ts i && !reserved.contains ts[i]!.text && !(viewInitializer? ts i).isSome

def editHead (ts : Array Token) (i limit : Nat) :=
  recordUpdate ts i limit ||
    (ts[i]!.text == "edit" && placeWord ts[i+1]!.text && (ts.extract i limit).any (·.text == "as"))

def first? (ts : Array Token) (start limit : Nat) (bare := nameHead ts start) : Option Nat := do
  let head := callee ts start limit
  guard (head < limit &&
    if head == start then bare && !editHead ts start limit else symbol ts head && ts[head]!.text != "parallel")
  let types := invokedTypes? ts head limit
  let i := through limit (selector ts types) (head+1)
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
      let out := if out.isEmpty then out else out.push (head.toSite.delimiter ",")
      arguments ts limit j (out ++ ts.extract i j) call
    else none
  else some (i,out)
termination_by limit-i
decreasing_by have := forward limit (attachedOperand ts call i) (i+1); omega

structure Group where
  first : Nat
  limit : Nat
  call : Bool

def group? (ts : Array Token) (start limit : Nat) : Option Group := do
  let bare := nameHead ts start
  if bare then
    let stop := through limit (namePart ts) (start+1)
    if start+1 < stop && stop < limit && ["=",":="].contains ts[stop]!.text then
      return ⟨start,stop,false⟩
  (first? ts start limit bare).map fun first => ⟨first,limit,true⟩

structure Insert extends Group where
  stop : Nat
  args : Array Token

/-- Find the operation in an outcome test before reading its operands. -/
def testHead? (ts : Array Token) (i : Nat) : Option Nat := do
  let head := if ts[i]!.text == "else" then i+1 else i
  guard (head+2 < ts.size && ["if","while","until"].contains ts[head]!.text)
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

def segmentEnd (ts : Array Token) (i : Nat) (test := tested? ts i) :=
  let last := Rows.stop ts i
  if test.isSome then through last (beforeTransfer ts) (i+1)
  else last

theorem segment_progress (live : i+1 < ts.size) : i < segmentEnd ts i := by
  unfold segmentEnd
  dsimp only
  split
  · exact forward _ _ _
  · exact Rows.advance (by omega) (by omega)

/-- Find an inline operation before static substitution so its operands
    retain their authored spacing and sites. -/
def inlineStart (ts : Array Token) (i limit : Nat) : Nat :=
  if ts[i]!.text == "if" || ts[i]!.text == "else" then
    match Layout.inlineStatement? (ts.extract i limit) false with
    | some pos => i+pos+1
    | none => i
  else i

def nameToken (t : Token) := t.text.front == '`' || Identifier.valid t.text

/-- A parenthesized value can itself receive a selector. -/
def receiverStart? (row : Array Token) (stop : Nat) : Option Nat := do
  let mut depth := 0
  for k in [:stop] do
    let j := stop-1-k
    let text := row[j]!.text
    if text == ")" || text == "]" then depth := depth + 1
    else if depth > 0 then
      if text == "(" || text == "[" then depth := depth - 1
      if depth == 0 && text == "(" then
        if j == 0 then return j
        let prev := row[j-1]!
        if !nameToken prev && !(prev.text matches ">" | ">>") then return j
        if reserved.contains prev.text && (j == 1 || inlineStart row 0 stop == j-1) then return j
    else if text != "?" && text != "." then
      guard (nameToken row[j]!)
      if j > 0 && row[j-1]!.text == "." then continue
      return j
  none

def statement (ts : Array Token) (i limit : Nat) (test := tested? ts i) : Nat :=
  let k := if ts[i]!.text == "then" && i != 0 && sameLine ts (i-1) i then i+1 else test.getD i
  if i < k && k < limit then k else inlineStart ts i limit

/-- An enclosing row can supply all three words of a static selector.
    Bare fields in its bracketed list never delimit calls. -/
def bracketSites (ts : Array Token) : Array Bool :=
  if ts.any (·.text == "[") then scan 0 0 (Array.emptyWithCapacity ts.size) else #[]
where
  scan (i depth : Nat) (out : Array Bool) : Array Bool :=
    if h : i < ts.size then
      let w := ts[i].text
      let next := if w == "[" then depth+1 else if w == "]" then depth-1 else depth
      scan (i+1) next (out.push (depth != 0))
    else out
  termination_by ts.size-i

def inspect (ts : Array Token) (i limit : Nat) (test := tested? ts i) : Option Insert := do
  let start := statement ts i limit test
  let group ← group? ts start limit
  -- An indented body makes this a header. The enclosing column may
  -- still supply the loop keyword. Inline tests keep their own call.
  guard (!(group.call && start == i && limit+1 < ts.size && ts[limit]!.column > ts[i]!.column))
  let (stop,args) ← arguments ts group.limit group.first #[] group.call
  return ⟨group,stop,args⟩

def Insert.write (ins : Insert) (ts : Array Token) (copied : Nat) (out : Array Token) :=
  let out := out ++ ts.extract copied ins.first
  if ins.call then
    let out := out.push (ts[ins.first]!.toSite.delimiter "(") ++ ins.args
    out.push (ts[ins.stop-1]!.toSite.delimiter ")")
  else out ++ ins.args

/-- Copy unchanged intervals only when an insertion is needed. -/
def walk (ts : Array Token) (i copied : Nat) (out : Array Token) : Array Token :=
  go (bracketSites ts) i copied out
where
  go (lists : Array Bool) (i copied : Nat) (out : Array Token) : Array Token :=
    if i+1 < ts.size then
      let inside := fun (k : Nat) => lists[k]?.getD false
      if inside i then
        go lists (through ts.size inside (i+1)) copied out
      else
        let test := tested? ts i
        let j := segmentEnd ts i test
        let next := match inspect ts i j test with
          | none => (copied,out)
          | some ins => (ins.stop,ins.write ts copied out)
        go lists j next.1 next.2
    else if copied == 0 then ts else out ++ ts.extract copied ts.size
  termination_by ts.size-i
  decreasing_by
    · have := forward ts.size (fun k => lists[k]?.getD false) (i+1); omega
    all_goals have := segment_progress (ts:=ts) (i:=i) (by omega); omega

end Calls

/-- Normalize statement operands before the ordinary call binder
    interprets modes, fresh results and the failure continuation. -/
def placeCalls (tokens : Array Token) := Calls.walk tokens 0 0 #[]

private def statementWords : Std.HashSet String :=
  Calls.reserved.insertMany ["then","or","try","invoke","isolated","permit","fn","move","as"]

def contextual (key : String) := Surface.reserved key || statementWords.contains key

end Vive.Surface.Frame.Logical
