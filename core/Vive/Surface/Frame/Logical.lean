-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Traversal
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Frame.Logical.CodeScope
import Vive.Surface.Frame.Logical.Static
import Vive.Surface.Frame.Logical.Layout.Line
import Vive.Surface.Frame.Logical.Updates
import Vive.Surface.Frame.Logical.ColumnTest
import Vive.Surface.Frame.Logical.AssignmentRules
import Vive.Surface.Frame.Family
import Vive.Surface.Frame.Codes

namespace Vive.Surface.Frame.Logical

namespace Layout

/-- Close deeper blocks at the first token of the next line. The
    current column and its parents form a nonempty indentation stack. -/
def align (path : String) (first : Token) (level : Nat) (parents : List Nat) (out : Array Token) :
    Except String (Array Token × List Nat) :=
  if level == first.column then .ok (out,parents)
  else match parents with
    | above :: rest =>
      if first.column < level then align path first above rest (out.push (first.toSite.token "}"))
      else mismatch
    | [] => mismatch
where
  mismatch := failAt path first.toSite "S_SYNTAX" s!"inconsistent indentation, align this statement at column {level}"

/-- Find the next physical line, stopping before the final marker.
    The flag records a possible qualified code name in this line. -/
def scan (tokens : Array Token) (row : Nat) (codes : Bool) (pos : Nat) (qualified : Bool) : Nat × Bool :=
  if h : pos+1 < tokens.size then
    let tok := tokens[pos]
    if tok.line == row then
      let found := if codes && !qualified then
        if tok.text == ":" then tokens[pos+1].text == ":" else tok.text.contains ':'
      else qualified
      scan tokens row codes (pos+1) found
    else (pos,qualified)
  else (pos,qualified)
termination_by tokens.size-pos

theorem scan_forward (tokens row codes pos qualified) : pos ≤ (scan tokens row codes pos qualified).1 := by
  rw [scan]
  split
  · dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ _) (scan_forward _ _ _ _ _)
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by tokens.size-pos

theorem scan_progress (active : pos+1 < tokens.size) :
    pos < (scan tokens tokens[pos].line codes pos false).1 := by
  rw [scan,dif_pos active]
  simp only [beq_self_eq_true,↓reduceIte]
  exact scan_forward _ _ _ _ _

def finish (eof : Token) (parents : List Nat) (out : Array Token) :=
  let close := eof.toSite.token "}"
  let out := parents.foldl (fun xs _ => xs.push close) out
  (out.push close).push eof

def Ending.opens : Ending → Bool
  | .block _ | .binding _ => true
  | _ => false

/-- Resolve any family labels, and require a deeper child for a block
    header. The pending delimiter still carries the header's location. -/
def render (path : String) (tokens : Array Token) (codes : Codes) (start stop : Nat)
    (qualified : Bool) : Except String Emission := do
  let line := tokens.extract start stop
  let input := if qualified then codes.resolve path line else .ok line
  let line ← input
  let indented := stop+1 < tokens.size && tokens[stop]!.column > line[0]!.column
  let emission ← emit path (placeFilterCall line) indented
  if emission.ending.opens && !indented then
    let first := line[0]!
    return ← failAt path first.toSite "S_SYNTAX"
      s!"expected an indented block after '{first.text}', start its body beyond column {first.column}"
  return emission

/-- Read the whole group before inserting statement delimiters when
    a destination introduces ordered values. -/
def assignmentEnd (ts : Array Token) (i last : Nat) :=
  if ResultRules.assignmentHead ts i last then
    Calls.through (ts.size-1) (fun j => Calls.sameLine ts (j-1) j || ts[j]!.column > ts[i]!.column) last
  else last

theorem assignment_forward (ts : Array Token) (i last : Nat) : last ≤ assignmentEnd ts i last := by
  unfold assignmentEnd
  split
  · exact Calls.forward _ _ _
  · exact Nat.le_refl _

def renderRegion (path : String) (ts : Array Token) (codes : Codes) (enabled : Bool)
    (i stop : Nat) (row : Nat × Bool) : Except String Emission := do
  if stop == row.1 then return ← render path ts codes i stop row.2
  let raw := ts.extract i stop
  let group ← if enabled then codes.resolve path raw else pure raw
  AssignmentRules.indented path group

def boundary (head : Token) (out : Array Token) :=
  if head.text == "\n" then out else out.push head

/-- Assemble braced syntax from consecutive lines. A generated line
    break closes nested indentation without introducing a scope. -/
def walk (path : String) (tokens : Array Token) (codes : Codes) (hasCodes : Bool)
    (pos level : Nat) (parents : List Nat) (out : Array Token) : Except String (Array Token) := do
  if active : pos+1 < tokens.size then
    let head := tokens[pos]
    let (out,parents) ← align path head level parents out
    if head.text == "{" || head.text == "}" || head.text == "\n" then
      walk path tokens codes hasCodes (pos+1) head.column parents (boundary head out)
    else
      have progress : pos < (scan tokens tokens[pos].line hasCodes pos false).1 := scan_progress active
      let row := scan tokens head.line hasCodes pos false
      have extended := assignment_forward tokens pos (scan tokens tokens[pos].line hasCodes pos false).1
      let stop := assignmentEnd tokens pos row.1
      let emission ← renderRegion path tokens codes hasCodes pos stop row
      let level := if emission.ending.opens then tokens[stop]!.column else head.column
      let parents := if emission.ending.opens then head.column :: parents else parents
      walk path tokens codes hasCodes stop level parents (emission.write out)
  else return finish tokens.back! parents out
termination_by tokens.size-pos
decreasing_by all_goals omega

def read (path : String) (tokens : Array Token) (codes : Codes) : Except String (Array Token) :=
  let first := tokens[0]!
  walk path tokens codes (!codes.direct.isEmpty || codes.indirect.isSome) 0 first.column [] #[first.toSite.token "{"]

end Layout

/-- An explicitly named formal or selected field keeps its spelling when a
    header opens an entire record. Two implicit names still need a selection. -/
def Header.bindings (h : Header) : List PlaceBinding := Id.run do
  let openings := h.inputs.filterMap (·.opening?)
  unless openings.any (fun b => b.names matches .fields []) do return openings
  let formals := h.declaration.procedure.get!.frame.formals.map (·.name)
  let selected := openings.flatMap fun b => match b.names with
    | .alias name => [name.text]
    | .fields names => names
    | .remaining _ => []
  let bound := Std.HashSet.ofList (formals ++ selected)
  return openings.map fun b =>
    if b.names matches .fields [] then {b with names := .remaining bound} else b

def Header.exits (h : Header) (arithmetic : ArithmeticMode := .checked)
    (qualifier := "") : Except String LogicalExits := do
  let procedure := h.declaration.procedure.get!
  let claimed := h.inputs.filter (·.mode == "take")
  let cleanup := fun (fields : List String) =>
    claimed.filter (fun p => !fields.contains p.name) |>.map (·.name)
  let floatParam ← if procedure.name.contains ':' then do
    let d ← Core.declaredProc procedure.name
    pure (if d.floatFamily then d.params.head? else none)
    else pure none
  return {
    floatParam, qualifier
    arithmetic := h.declaration.wordArithmetic.getD arithmetic
    success := h.outputs.map (·.name), failure := h.failure
    resultDefaults := h.outputs.filterMap (·.defaultValue?)
    clearSuccess := cleanup (h.outputs.map (·.name)), clearFailure := cleanup h.failure
    declaration := h.declaration.header
    inputGroups := h.inputGroups, headers := h.headers
    openings := h.bindings
    readOnly := Schema.readOnlyNames h.inputs
  }

def CodeScope.forHeader (codes : Codes) (types : TypeNames) (h : Header) :=
  CodeScope.withTypes codes (types.shadow h.declaration.procedure.get!.name)

structure ScopedBody where
  tokens : Array Token
  members : CodeSymbols := .none
  deriving Inhabited

def normalizeBody (path : String) (ts : Array Token) : Except String (Array Token) := do
  Updates.expand path (← ColumnTest.expand path ts)

namespace InputGroup

/-- Match just the parameter prefix. Remaining record fields, views and
    methods are handled by the ordinary selector parser. -/
def member? (groups : Source.InputGroups) (ts : Array Token) (i : Nat) (key : String) :
    Option (String × Nat) :=
  if let some name := groups.members[key]? then some (name,i)
  else if _h : i+1 < ts.size then
    if ts[i]!.text == "." then member? groups ts (i+2) (key ++ "." ++ ts[i+1]!.text) else none
  else none
termination_by ts.size - i

/-- A local header is read in its enclosing signature table. Its paths start
    in the body and end at the matching brace or return to its indentation.
    Leave the header itself (including any inline body) to the local reader. -/
private def nestedScopes (path : String) (h : Header) (braced : Bool)
    (ts : Array Token) : Array Source.InputGroups := Id.run do
  let mut result := Array.mkEmpty ts.size
  let mut stack : List (Nat × Source.InputGroups) := []
  let mut level := 0
  let mut body := 0
  for i in [:ts.size] do
    let token := ts[i]!
    if braced then
      if token.text == "{" then level := level + 1
      else if token.text == "}" then level := level - 1
    else if i == 0 || !Calls.sameLine ts i (i-1) then level := token.column
    if i < body then
      result := result.push {}
      continue
    stack := stack.dropWhile (·.1 >= level)
    let visible := stack.head?.map Prod.snd |>.getD h.inputGroups
    if token.text == "fn" && i > 0 && ["=","move"].contains ts[i-1]!.text then
      body := if braced then Calls.through ts.size (fun j => !["{",";","<eof>"].contains ts[j]!.text) (i+1)
              else (Layout.scan ts token.line false (i+1) false).1
      let params := ts.extract (i+1) body
      if !visible.widths.isEmpty || params[0]?.any (·.text == ":") || params.any (·.text == "..") then
        if let .ok local_ := localHeader path none h.headers token "local_fn" params then
          stack := (level,local_.visibleInputs visible) :: stack
    result := result.push visible
  return result

/-- The last body token is the parser's end marker. -/
def write (path : String) (scopes : Nat → Source.InputGroups) (ts : Array Token) (i : Nat)
    (out : Array Token) : Except String (Array Token) := do
  if h : i+1 < ts.size then
    let groups := scopes i
    let t := ts[i]
    let prev := if i == 0 then "" else ts[i-1]!.text
    if ![".","::"].contains prev then
      if groups.widths.contains t.text then
        if let some (name,stop) := member? groups ts (i+1) t.text then
          let value := {t with text := name, width := ts[stop-1]!.endColumn - t.column}
          return ← write path scopes ts (max stop (i+1)) (out.push value)
        -- An override label names a parameter of the callee.
        unless prev == ".." || ts[i+1].text == ":" do
          failAt path t.toSite "S_SIGNATURE" s!"select or forward an input of '{t.text}'"
      if let some p := groups.paths[t.text]? then
        let name := ".".intercalate p
        failAt path t.toSite "S_SIGNATURE" s!"input '{name}' needs its qualified spelling"
    return ← write path scopes ts (i+1) (out.push t)
  else return out.push ts.back!
termination_by ts.size - i
decreasing_by all_goals omega

def bind (path : String) (h : Header) (ts : Array Token) (braced := false) :=
  if ts.isEmpty then .ok ts
  else if !h.headers.signatures.isEmpty && ts.any (·.text == "fn") then
    let scopes := nestedScopes path h braced ts
    write path (fun i => scopes[i]!) ts 0 (Array.mkEmpty ts.size)
  else if h.inputGroups.widths.isEmpty then .ok ts
  else write path (fun _ => h.inputGroups) ts 0 (Array.mkEmpty ts.size)

end InputGroup

def prepareBody (path : String) (tokens : Array Token) (tables : Family.Scope) (names : List CodeSelection) (h : Header := default) :
    Except String ScopedBody := do
  let (groups,scopedBody) ← CodeScope.read path tokens tables.codes names
  let expanded ← Static.expandWithQueries tables path (placeCalls scopedBody)
  let rules ← ResultRules.expand path expanded.tokens
  let qualified ← CodeScope.resolve path groups (← InputGroup.bind path h (selectPaths rules))
  let result ← normalizeBody path (← Layout.read path (markedInputs qualified) tables.codes)
  let keys := CodeScope.queries tables.codes groups qualified expanded.queries
  return ⟨result,⟨CodeScope.symbols groups result,keys⟩⟩

def Header.expressionBody (h : Header) (path : String) (tables : Family.Scope := {}) : Except String ScopedBody := do
  let s := h.expression[0]!.toSite
  let body := if h.expression[0]!.text == "if" || h.outputs.isEmpty then h.expression
    else Terminal.result h.expression
  prepareBody path (body.push (s.token "<eof>")) tables h.codeNames h

def privateTokens (sites : Array RowOrigin) (ts : Array Token) : Array Token :=
  if sites.isEmpty then ts else ts.map fun t =>
    if sites[t.line-1]?.any (fun row => row.fragment.isSome &&
        t.text.startsWith privateStem && row.marked t.column t.text.length) then
      {t with text := privateSymbol t.text}
    else t

def Header.indented (h : Header) (path : String) (ts : Array Token) :=
  if h.outputs.any (·.name == anonymousResult) then Terminal.mark path ts else .ok ts

def Header.body (h : Header) (path source : String) (firstLine : Nat) (tables : Family.Scope := {})
    (sites : Array RowOrigin := #[]) : Except String ScopedBody := do
  let tokens ← lexFrame path source firstLine
  if h.expression.isEmpty then prepareBody path (← h.indented path (privateTokens sites tokens)) tables h.codeNames h
  else if _extra : tokens.size > 1 then
    failAt path tokens[0].toSite "S_SYNTAX" "unexpected indented text after an inline body"
  else h.expressionBody path tables

end Vive.Surface.Frame.Logical
