-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.Logical.Layout.Line
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.TypePolicy

/-! Normalize bindings and field updates before the typed statement
    reader and its independent correspondence reader. Each operand keeps
    its source tokens so name resolution happens at the individual write. -/
namespace Vive.Surface.Frame.Logical.Updates

/-- Projected names and numeric updates share the indexed place writer. -/
def writesPlace (cursor : Cursor) (name next : String) : Bool :=
  if next == "=" then cursor.fieldNames[name]?.any (·.projected)
  else cursor.tokens[cursor.pos+2]?.any (·.text == "=") && (IntegerOp.parse? next).isSome

/-- Generated writes can prefix their right side with this single token.
    The source spelling `checked field` lexes as two identifiers. -/
def checkedField := "checked field"

private def initializer : Parse Expr := do
  let marker ← Surface.peek
  if ← Surface.accept checkedField then return .unary marker (← valueExpression)
  valueExpression

def writeValue (allowUpdate : Bool) : Parse (Option Token × Expr) := do
  let op ← if allowUpdate then Surface.Parser.assignmentOp false else Surface.expect "=" *> pure none
  return (op,← initializer)

structure Span where
  start : Nat
  stop : Nat

/-- Preserve the operand for its typed lexical scope. Generic arguments on
    calls use the expression reader's angle lookahead. -/
private def operand (stops : List String) : Parse Span := do
  let before ← get
  let mut closing := []
  repeat
    let t ← Surface.peek
    if closing.isEmpty && stops.contains t.text then break
    if t.text == "<eof>" || t.text == ";" then Surface.syntaxError t "incomplete field update"
    discard Surface.take
    match t.text with
    | "(" => closing := ")" :: closing
    | "[" => closing := "]" :: closing
    | ")" | "]" =>
      unless closing.head? == some t.text do Surface.syntaxError t s!"unexpected {t.text} in field update"
      closing := closing.tail!
    | _ => discard <| Surface.Parser.applicationName t
  let stop := (← get).pos
  if stop == before.pos then Surface.syntaxError (← Surface.peek) "expected an expression"
  return ⟨before.pos,stop⟩

structure Fields where
  target : Span
  indices : List Span
  members : List (Nat × Span)
  checked : Bool

/-- Retain the receiver spelling and identify each dynamic index. -/
private def receiver (stop : Option Nat := none) : Parse (Span × List Span) := do
  let start := (← get).pos
  discard Surface.take
  let mut indices := []
  repeat
    if stop == some (← get).pos then break
    if ← Surface.accept "." then discard parseName
    else if ← Surface.accept "[" then
      let first ← Surface.peek
      let index ← operand ["]"]
      if index.stop != index.start+1 || !first.text.front.isDigit then indices := index :: indices
      Surface.expect "]"
    else break
  return (⟨start,(← get).pos⟩,indices.reverse)

def read : Parse Fields := do
  Surface.expect "set"
  let (target,indices) ← receiver none
  Surface.expect "("
  let mut fields := []
  let mut seen : Std.HashSet String := {}
  repeat
    let pos := (← get).pos
    let key ← Surface.Parser.fieldLabel
    if seen.contains key.text then Surface.syntaxError key s!"duplicate field '{key.text}'"
    seen := seen.insert key.text
    let value ← if ← Surface.accept ":" then operand [",", ")"] else pure ⟨pos,pos+1⟩
    fields := (pos,value) :: fields
    unless ← Surface.accept "," do break
  Surface.expect ")"
  let checked ← Surface.accept "?"
  Surface.expect ";"
  return ⟨target,indices,fields.reverse,checked⟩

/-- Like the cursor, use the final marker at the end of the stream. -/
def tokenAt (ts : Array Token) (i : Nat) := if h : i < ts.size then ts[i] else ts.back!

/-- A private slot preserves the index and its integer type before any writes. -/
def capture (ts : Array Token) (target : Span) (dest out : Array Token) :
    List Span → Array Token × Array Token
  | [] => (dest ++ ts.extract target.start target.stop,out)
  | index :: more =>
    let at_ := (tokenAt ts (index.start-1)).toSite.token
    let slot := at_ (privateSymbol (privateStem ++ s!"#index{index.start}"))
    let out := out ++ #[slot,at_ ":="] ++
      ts.extract index.start index.stop ++ #[at_ ";"]
    let dest := (dest ++ ts.extract target.start index.start).push slot
    capture ts {target with start := index.stop} dest out more

def assign (path : String) (ts dest out : Array Token) (checked : Bool) :
    List (Nat × Span) → Except String (Array Token)
  | [] => .ok out
  | (pos,value) :: more => do
    let key := tokenAt ts pos
    let at_ := key.toSite.token
    let marker := if checked then #[at_ checkedField] else #[]
    let row ← Layout.emit path (dest ++ #[at_ ".",key,at_ "="] ++ marker ++ ts.extract value.start value.stop) false
    let written := out ++ row.tokens
    let out := if row.ending matches .semi _ then written.push (at_ ";") else written
    assign path ts dest out checked more

/-- At a statement boundary a colon can end a label. Inside an
    expression, e.g. `Item(..0, flag: set in (lo+1)..hi)`, it cannot. -/
private def atHead (ts : Array Token) : Nat → Bool
  | 0 => true
  | i+1 => match ts[i]!.text with
    | "{" | "}" | ";" => true
    | ":" => i > 0 && atHead ts (i-1)
    | _ => false

private def statementStart (ts : Array Token) : Nat → Nat
  | 0 => 0
  | i+1 => if atHead ts i then i else statementStart ts i

/-- Supply the selected place as the first argument of a direct call. -/
private def callAssignment (marker : Nat) : Parse (Span × List Span × Nat) := do
  let (target,indices) ← receiver (some marker)
  Surface.expect "."
  Surface.expect "="
  discard <| Surface.Parser.applicationName (← parseName)
  Surface.expect "("
  let args := (← get).pos
  unless (← Surface.peek).text == ")" do discard <| operand [")"]
  Surface.expect ")"
  discard <| Surface.accept "?"
  Surface.expect ";"
  -- The assignment reader retains named indices across intervening edits.
  -- Save every dynamic index if a later index may itself change an earlier one.
  let singleNames := indices.all fun i => i.stop == i.start+1
  return (target,if singleNames then [] else indices,args)

private def unitUpdate (ts : Array Token) (i : Nat) : Bool :=
  let op := ts[i]!
  (op.text == "+" || op.text == "-") && ts[i+1]?.any (fun t =>
    t.text == op.text && t.line == op.line && t.column == op.endColumn) && ts[i+2]?.any (·.text == ";")

/-- A name or call spelled `fn` is still an expression. A lexical
    function supplies a block or an expression body after its header. -/
private def functionBody (ts : Array Token) (start : Nat) : Bool := Id.run do
  unless Layout.Line.functionHead ts start do return false
  let mut depth := 0
  for i in [start+1:ts.size] do
    let word := ts[i]!.text
    if depth == 0 then
      if [";", "}"].contains word then return false
      if ["{", "=", "=>"].contains word then return true
    if word == "(" || word == "[" then depth := depth + 1
    if word == ")" || word == "]" then depth := depth - 1
  return false

private def freshBinding? (ts : Array Token) (i : Nat) : Option Nat := do
  guard (atHead ts i)
  if Layout.Line.word ts (i+1) ":=" && functionBody ts (i+2) then return i+1
  let head := ts[i]!.text
  if head == "using" then return ← typedInitializer? ts (Layout.Line.usingName ts i)
  if Layout.Line.word ts (i+1) ":" then return ← typedInitializer? ts i
  guard (placeName head && !Calls.reserved.contains head)
  let stop := Calls.through ts.size (fun j => placeName ts[j]!.text) (i+1)
  typedInitializer? ts (stop-1)

def scan (path : String) (ts : Array Token) (i copied : Nat) (out : Array Token) : Except String (Array Token) :=
  if i < ts.size then
    if let some eq := freshBinding? ts i then
      let acc := out ++ ts.extract copied i
      let acc := if ts[i]!.text == "using" then acc else acc.push (ts[i]!.toSite.token "let")
      let acc := (acc ++ ts.extract i eq).push ((tokenAt ts eq).toSite.token "=")
      scan path ts (max (i+1) (eq+1)) (eq+1) acc
    else if ts[i]!.text == "." && ts[i+1]?.any (·.text == "=") then
      let start := statementStart ts i
      match callAssignment i {path,tokens:=ts,pos:=start,logicalFrame:=true} with
      | .error e _ => .error e
      | .ok (target,indices,args) c =>
        let (dest,initial) := capture ts target #[] (out ++ ts.extract copied start) indices
        let acc := initial ++ dest ++ ts.extract (i+1) args ++ dest
        let acc := if ts[args]!.text == ")" then acc else acc.push (ts[i]!.toSite.token ",")
        scan path ts (max (i+1) c.pos) c.pos (acc ++ ts.extract args c.pos)
    else if unitUpdate ts i then
      let token := ts[i]!.toSite.token
      let acc := ((out ++ ts.extract copied (i+1)).push (token "=")).push (token "1")
      scan path ts (i+2) (i+2) acc
    else if Calls.recordUpdate ts i ts.size && atHead ts i then
      match read {path,tokens:=ts,pos:=i,logicalFrame:=true} with
      | .error e _ => .error e
      | .ok fields c => do
        let (dest,initial) := capture ts fields.target #[] (out ++ ts.extract copied i) fields.indices
        let more ← assign path ts dest initial fields.checked fields.members
        scan path ts (max (i+1) c.pos) c.pos more
    else scan path ts (i+1) copied out
  else .ok (if copied == 0 then ts else out ++ ts.extract copied ts.size)
termination_by ts.size-i

def expand (path : String) (tokens : Array Token) := scan path tokens 0 0 #[]

end Vive.Surface.Frame.Logical.Updates
