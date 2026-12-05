-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Conditional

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

namespace Line

def transfers := ["return","fail","goto","break","continue"]
def controls := ["if","else","while","for","with","match","retry","repeat"]
def updates := ["+","-","*","/","%","+%","-%","*%","&","|","^","<<",">>","<<%",">>%"]

def word (line : Array Token) (i : Nat) (text : String) := line[i]?.any (·.text == text)

def arrow (line : Array Token) : Option Nat :=
  if word line 1 "=>" then some 1
  else if word line 1 "|" || word line 1 "(" then line.findIdx? (·.text == "=>")
  else none

def pending (line : Array Token) (indented : Bool) (arm : Option Nat) :=
  let first := line[0]!.text
  let assigned := word line 1 "=" || word line 1 ":=" || word line 2 "="
  (!assigned && controls.contains first && !(first == "match" && word line 1 "(") && line.back!.text != ":") ||
    arm == some (line.size-1) ||
    (indented && first == "let" && line.any (·.text == "fn")) ||
    (indented && first == "using" && (line.size == 2 && !word line 1 ":" || word line 2 ":=")) ||
    (first == "on" && line.size == 2 && line.back!.text == "fail")

def recovery (line : Array Token) (opens : Bool) :=
  if opens then none else (line.findIdx? (·.text == "or")).filter fun n => word line (n+1) "return"

def assignment (line : Array Token) :=
  (line.findIdx? (·.text == "=")).filter fun i =>
    word line (i+1) "if" && (i == 1 || word line 1 "," || word line 1 ".")

/-- With an indented body a transfer name can occur as a place in
    the condition. -/
def transfer (line : Array Token) (opens indented : Bool) :=
  if opens && line[0]!.text == "if" then
    Conditional.boundary line ("then" :: if indented then ["return","fail"] else transfers)
  else none

def byteKeys (seen : List Token) : List Token → Option (List Token)
  | [] => none
  | [key] => if key.text.startsWith "\"" then some (key :: seen).reverse else none
  | key :: bar :: rest =>
    if key.text.startsWith "\"" && bar.text == "|" then byteKeys (key :: seen) rest else none

def byteChoices (line : Array Token) (i : Nat) :=
  if line[0]!.text.startsWith "\"" && i > 1 && line.size == i+2 && line.back!.text.front.isDigit then
    byteKeys [] (line.extract 0 i).toList
  else none

inductive Form
  | handler (pos : Nat)
  | assignment (pos : Nat)
  | result
  | transfer (pos : Nat)
  | alternatives (pos : Nat) (keys : List Token)
  | arm (pos : Nat) (opens : Bool)
  | plain (opens : Bool)

def classify (line : Array Token) (indented : Bool) : Form := Id.run do
  let arm := arrow line
  let opens := pending line indented arm
  if let some i := recovery line opens then return .handler i
  if let some i := assignment line then return .assignment i
  if let some i := transfer line opens indented then
    if line[i]!.text == "then" then return .result
    return .transfer i
  if let some i := arm then
    if let some keys := byteChoices line i then return .alternatives i keys
    return .arm i opens
  return .plain opens

def handler (line : Array Token) (i : Nat) :=
  let site := line[i]!.toSite
  #[site.token "{",site.token "on",site.token "fail"] ++ line.extract (i+1) line.size ++
    #[site.token ";"] ++ line.extract 0 i ++ #[site.token ";",site.token "}"]

def exit (line : Array Token) (i : Nat) :=
  let site := line[0]!.toSite
  line.extract 0 i ++ #[site.token "{"] ++ line.extract i line.size ++ #[site.token ";",site.token "}"]

/-- Each byte key has its own constant exit so the extent dispatch
    can specialize individual buckets. -/
def alternatives (line : Array Token) (i : Nat) (keys : List Token) :=
  keys.foldl (init:=#[]) fun acc key =>
    let site := key.toSite
    acc ++ #[site.token "case",key,line[i]!,site.token "{",site.token "return",line.back!,site.token ";",site.token "}"]

def caseHead (line : Array Token) (i : Nat) := #[line[0]!.toSite.token "case"] ++ line.extract 0 (i+1)

def caseBody (path : String) (line : Array Token) (i : Nat) : Except String (Array Token) := do
  let first := line[0]!.toSite
  let last := line.back!.toSite
  let body := line.extract (i+1) line.size
  let acc := (caseHead line i).push (first.token "{")
  if body[0]!.text == "if" then
    let arms ← Conditional.arms path body #[first.token "return"]
    return (acc ++ arms).push (last.token "}")
  let value := !transfers.contains body[0]!.text && !word body 1 "="
  let acc := if value then acc.push (body[0]!.toSite.token "return") else acc
  return ((acc ++ body).push (last.token ";")).push (last.token "}")

def update (line : Array Token) :=
  if line.size ≥ 3 && line[2]!.text == "=" && updates.contains line[1]!.text then
    let first := line[0]!
    (#[first,line[2]!,first,line[1]!,first.toSite.token "("] ++ line.extract 3 line.size).push (line.back!.toSite.token ")")
  else line

def ending (line : Array Token) (opens : Bool) : Ending :=
  let first := line[0]!
  if opens then
    if first.text == "using" then .binding first else .block first
  else if line.back!.text == ":" then .complete else .semi first.toSite

def spell (path : String) (line : Array Token) : Form → Except String Emission
  | .handler i => .ok ⟨handler line i,.complete⟩
  | .assignment i => do
    let arms ← Conditional.arms path (line.extract (i+1) line.size) (line.extract 0 (i+1))
    return ⟨arms,.complete⟩
  | .result => do
    let arms ← Conditional.arms path line #[line[0]!.toSite.token "return"]
    return ⟨arms,.complete⟩
  | .transfer i => .ok ⟨exit line i,.complete⟩
  | .alternatives i keys => .ok ⟨alternatives line i keys,.complete⟩
  | .arm i true => .ok ⟨caseHead line i,.block line[0]!⟩
  | .arm i false => do return ⟨← caseBody path line i,.complete⟩
  | .plain opens => .ok ⟨update line,ending line opens⟩

end Line

def emit (path : String) (line : Array Token) (indented : Bool) :=
  Line.spell path line (Line.classify line indented)

end Vive.Surface.Frame.Logical.Layout
