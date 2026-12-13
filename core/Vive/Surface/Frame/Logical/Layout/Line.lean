-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Surface.Frame.Logical.Conditional
import Vive.Surface.Frame.Family.Private
import Vive.Surface.IntegerOp

/-! Classify one logical line in context and spell its braced form.
    A complete form carries its own terminators. An ordinary statement
    needs a semicolon. A block header opens a brace at its source site. -/
namespace Vive.Surface.Frame.Logical.Layout

inductive Ending where
  | complete
  | semi (site : Site)
  | block (header : Token)
  | binding (header : Token)

structure Emission where
  tokens : Array Token
  ending : Ending

def Emission.write (e : Emission) (out : Array Token) :=
  match e.ending with
  | .complete => out ++ e.tokens
  | .semi site => (out ++ e.tokens).push (site.token ";")
  | .block first => (out ++ e.tokens).push (first.toSite.token "{")
  | .binding first => ((out.push (first.toSite.token "{")) ++ e.tokens).push (first.toSite.token ";")

abbrev insertedBefore := Token.insertedBefore

namespace Line

def exitWord (text : String) := text == "return" || text == "fail"

def transfers := ["return","fail","yield","goto","break","continue"]
def controls := ["if","else","while","for","with","match","retry","repeat"]

def word (line : Array Token) (i : Nat) (text : String) := line[i]?.any (·.text == text)

def functionHead (line : Array Token) (i : Nat) :=
  word line i "fn" || (word line i "move" && word line (i+1) "fn")

/-- A place or call named `fn` ends at the next declaration. A lexical
    function may group bare parameters or results. When reading a template
    row, its body may start on the next row. -/
def functionBody (ts : Array Token) (start : Nat) (bodyFollows := false) : Bool := Id.run do
  unless functionHead ts start do return false
  let first := if word ts start "move" then start+2 else start+1
  let mut grouped := ts[first]?.any fun t => Identifier.valid t.text || ["..","&","?"].contains t.text
  let mut depth := 0
  for i in [first:ts.size] do
    let key := ts[i]!.text
    if depth == 0 then
      if [";", "}"].contains key || (key == "," && !grouped) then return false
      if ["{", "=>"].contains key then return true
      if key == "->" || key == "!" then grouped := true
    if key == "(" || key == "[" then depth := depth + 1
    if key == ")" || key == "]" then depth := depth - 1
  return bodyFollows

def functionBinding (line : Array Token) (eq : Nat) :=
  word line eq "=" && functionBody line (eq+1)

def arrow (line : Array Token) : Option Nat :=
  if word line 1 "=>" then some 1
  else if word line 1 "|" || word line 1 "," || word line 1 "(" then line.findIdx? (·.text == "=>")
  else none

def usingName (ts : Array Token) (i : Nat) :=
  if word ts (i+1) "on" && word ts (i+2) "fail" then i+3 else i+1

/-- An indented body completes a stored function. A propagated call
    or a complete expression body starts an ordinary cleanup scope. -/
def storedHeader (line : Array Token) :=
  word line (usingName line 0 + 1) ":" && line.back!.text != "?" &&
    (line.findIdx? (·.text == ":=")).any (fun eq =>
      functionHead line (eq+1) && !functionBody line (eq+1))

def usingBlock (line : Array Token) :=
  let i := usingName line 0
  (line.size == i+1 && !word line i ":") ||
    word line (i+1) ":=" || word line (i+1) "=" || word line (i+1) ":"

/-- A match can supply the whole result of a transfer or binding. -/
def valueSource (ts : Array Token) (i : Nat) :=
  word ts i "match" && ["return","fail","yield",":=","="].contains ts[i-1]!.text &&
    !(word ts (i+1) "(" && ts[i]!.endColumn == ts[i+1]!.column)

def valueIndex? (line : Array Token) (i := 1) : Option Nat :=
  if i < line.size then
    if valueSource line i then some i else valueIndex? line (i+1)
  else none
termination_by line.size-i

def valueHeader (line : Array Token) := (valueIndex? line).isSome

def pending (line : Array Token) (indented : Bool) :=
  let first := line[0]!.text
  let assigned := word line 1 "=" || word line 1 ":=" || word line 2 "="
  (!assigned && controls.contains first && !(first == "match" && word line 1 "(" && line[0]!.endColumn == line[1]!.column) && line.back!.text != ":") ||
    (indented && valueHeader line) ||
    (first == "scope" && line.size == 1) ||
    (indented && first == "edit" && line.any (·.text == "as")) ||
    (indented && (word line 1 ":" || word line 1 ":=") && line.any (·.text == "fn")) ||
    (indented && first == "using" && usingBlock line) ||
    (first == "on" && line.size == 2 && line.back!.text == "fail")

def recovery (line : Array Token) (opens : Bool) :=
  if opens then none else (line.findIdx? (·.text == "or")).filter fun n => word line (n+1) "return"

/-- A tuple assignment stages the values of one selected branch. A
    single destination uses the ordinary conditional expression. -/
def assignment (line : Array Token) :=
  (line.findIdx? (·.text == "=")).filter fun i =>
    word line (i+1) "if" && (line.extract 0 i).any (·.text == ",")

/-- With an indented body a transfer name can occur as a place in
    the condition. -/
def transfer (line : Array Token) (opens indented : Bool) :=
  if opens && line[0]!.text == "if" then
    Conditional.boundary line ("then" :: if indented then ["return","fail","yield"] else transfers)
  else none

inductive Form where
  | handler (pos : Nat)
  | assignment (pos : Nat)
  | transfer (pos : Nat)
  | plain (opens : Bool)

def classify (line : Array Token) (indented : Bool) : Form := Id.run do
  let opens := pending line indented
  if let some i := recovery line opens then return .handler i
  if let some i := assignment line then return .assignment i
  if let some i := transfer line opens indented then return .transfer i
  return .plain opens

def handler (line : Array Token) (i : Nat) :=
  let site := line[i]!.toSite
  #[site.token "{",site.token "on",site.token "fail"] ++ line.extract (i+1) line.size ++
    #[site.token ";"] ++ line.extract 0 i ++ #[site.token ";",site.token "}"]

def exit (line : Array Token) (i : Nat) :=
  let site := line[0]!.toSite
  line.extract 0 i ++ #[site.token "{"] ++ line.extract i line.size ++ #[site.token ";",site.token "}"]

def caseHead (line : Array Token) (i : Nat) := #[line[0]!.toSite.token "case"] ++ line.extract 0 (i+1)

/-- A table binder can look like a second destination until it becomes an
    operator. Remove only the inserted separator and let the place writer
    read the operator and its operand in either layout. -/
def tableUpdate (line : Array Token) :=
  if line.size ≥ 4 && line[1]!.text == "," && insertedBefore line[1]! line[2]! &&
      line[3]!.text == "=" && (IntegerOp.parse? line[2]!.text).isSome then
    #[line[0]!] ++ line.extract 2 line.size
  else line

def ending (line : Array Token) (opens : Bool) : Ending :=
  let first := line[0]!
  if opens then
    if first.text == "using" && !storedHeader line then .binding first else .block first
  else if line.back!.text == ":" then .complete else .semi first.toSite

def spell (path : String) (line : Array Token) : Form → Except String Emission
  | .handler i => .ok ⟨handler line i,.complete⟩
  | .assignment i => do
    let arms ← Conditional.arms path (line.extract (i+1) line.size) (line.extract 0 (i+1))
    return ⟨arms,.complete⟩
  | .transfer i => .ok ⟨exit line i,.complete⟩
  | .plain opens => .ok ⟨tableUpdate line,ending line opens⟩

def read (path : String) (line : Array Token) (indented : Bool) :=
  spell path line (classify line indented)

end Line

/-- An inline statement closes its own block and owns any refusal edge. -/
def thenStatement? (line : Array Token) (indented : Bool) : Option Nat := do
  guard (!indented)
  let start := if Line.word line 0 "else" then 1 else 0
  guard (Line.word line start "if")
  let branch := if start == 0 then line else line.extract start line.size
  let i ← Line.transfer branch (Line.pending branch false) false
  guard (Line.word branch i "then")
  let pos := i + start
  guard (pos+1 < line.size)
  return pos

/-- The marker immediately precedes the statement. An 'else if'
    continues the conditional and uses its own 'then' marker. -/
def inlineStatement? (line : Array Token) (indented : Bool) :=
  if !indented && Line.word line 0 "else" && line[1]?.any (fun t => t.text != "if" && placeName t.text) then
    some 0
  else thenStatement? line indented

def inlineHeader (line : Array Token) (pos : Nat) :=
  if Line.word line pos "=>" then Line.caseHead line pos
  else line.extract 0 (max pos 1)

def encloseStatement (path : String) (line : Array Token) (pos : Nat) (child : Emission) : Except String Emission :=
  match child.ending with
  | .block t | .binding t => failAt path t.toSite "S_SYNTAX" s!"expected a complete statement after {line[pos]!.text}"
  | _ =>
    let site := line[0]!.toSite
    -- Keep the leading 'else' in the header. A later 'then' is a separator.
    let body := child.write ((inlineHeader line pos).push (site.token "{"))
    .ok ⟨body.push (site.token "}"),.complete⟩

def emitStatement (path : String) (line : Array Token) (indented : Bool) : Except String Emission :=
  match inlineStatement? line indented with
  | none => Line.read path line indented
  | some i => do
    let child ← Line.read path (line.extract (i+1) line.size) false
    encloseStatement path line i child

/-- Both spellings of a match arm run an ordinary scoped statement. -/
def emit (path : String) (line : Array Token) (indented : Bool) : Except String Emission :=
  match Line.arrow line with
  | none => emitStatement path line indented
  | some i =>
    if i+1 < line.size then do
      let child ← emitStatement path (line.extract (i+1) line.size) false
      encloseStatement path line i child
    else .ok ⟨Line.caseHead line i,.block line[0]!⟩

end Vive.Surface.Frame.Logical.Layout
