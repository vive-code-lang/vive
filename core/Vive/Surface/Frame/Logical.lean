-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Traversal
import Vive.Surface.Frame.Body
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Frame.Logical.CodeScope
import Vive.Surface.Frame.Logical.Static
import Vive.Surface.Frame.Logical.Updates
import Vive.Surface.Frame.Logical.ColumnTest
import Vive.Surface.Frame.Logical.Calls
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

abbrev scan := Rows.scan

abbrev scan_progress := @Rows.scan_progress

def finish (eof : Token) (parents : List Nat) (out : Array Token) :=
  let close := eof.toSite.token "}"
  let out := parents.foldl (fun xs _ => xs.push close) out
  (out.push close).push eof

def Ending.opens : Ending → Bool
  | .block _ | .binding _ => true
  | _ => false

/-- Only an inline arm directly under a value match supplies an implicit
    result. Indented statements select their own transfers. -/
def armRow (line : Array Token) (value : Bool) :=
  match if value then Line.arrow line else none with
  | none => line
  | some i =>
    if fit : i+1 < line.size then
      let t := line[i+1]
      if Line.transfers.contains t.text then line
      else line.insertIdx (i+1) (t.toSite.token "yield") (Nat.le_of_lt fit)
    else line

/-- Resolve any family labels, and require a deeper child for a block
    header. The pending delimiter still carries the header's location. -/
def render (path : String) (tokens : Array Token) (codes : Codes) (start stop : Nat)
    (qualified value : Bool) : Except String Emission := do
  let line := tokens.extract start stop
  let input := if qualified then codes.resolve path line else .ok line
  let line ← input
  let indented := stop+1 < tokens.size && tokens[stop]!.column > line[0]!.column
  let emission ← emit path (armRow (placeFilterCall line) value) indented
  if emission.ending.opens && !indented then
    let first := line[0]!
    return ← failAt path first.toSite "S_SYNTAX"
      s!"expected an indented block after '{first.text}', start its body beyond column {first.column}"
  return emission

def boundary (head : Token) (out : Array Token) :=
  if head.text == "\n" then out else out.push head

def armsAt (column : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => if c > column then armsAt column cs else c :: cs

@[inline] def isArm (column : Nat) : List Nat → Bool
  | [] => false
  | c :: _ => c == column

/-- Assemble braced syntax from consecutive lines. A generated line
    break closes nested indentation without introducing a scope. -/
def walk (path : String) (tokens : Array Token) (codes : Codes)
    (pos level : Nat) (parents values : List Nat) (out : Array Token) : Except String (Array Token) := do
  if active : pos+1 < tokens.size then
    let head := tokens[pos]
    let (out,parents) ← align path head level parents out
    let values := armsAt head.column values
    if head.text == "{" || head.text == "}" || head.text == "\n" then
      walk path tokens codes (pos+1) head.column parents values (boundary head out)
    else
      have progress : pos < (scan tokens tokens[pos].line true pos false).1 := scan_progress active
      let row := scan tokens head.line true pos false
      let stop := row.1
      let emission ← render path tokens codes pos stop row.2 (isArm head.column values)
      let level := if emission.ending.opens then tokens[stop]!.column else head.column
      let parents := if emission.ending.opens then head.column :: parents else parents
      let values := if emission.ending.opens && Line.valueHeader emission.tokens then level :: values else values
      walk path tokens codes stop level parents values (emission.write out)
  else return finish tokens.back! parents out
termination_by tokens.size-pos
decreasing_by all_goals omega

def read (path : String) (tokens : Array Token) (codes : Codes) : Except String (Array Token) :=
  let first := tokens[0]!
  walk path tokens codes 0 first.column [] [] #[first.toSite.token "{"]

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

def Header.exits (h : Header) (arithmetic : ArithmeticMode := h.arithmetic)
    (qualifier := h.qualifier) : Except String LogicalExits := do
  let procedure := h.declaration.procedure.get!
  let claimed := h.inputs.filter (·.mode == "take")
  let cleanup := fun (fields : List String) =>
    claimed.filter (fun p => !fields.contains p.name) |>.map (·.name)
  let floatParam ← if procedure.name.contains ':' then do
    let d ← Core.declaredProc procedure.name
    pure (if d.floatFamily then d.params.head? else none)
    else pure none
  return {
    floatParam, qualifier, masked := h.masked
    arithmetic := h.declaration.wordArithmetic.getD arithmetic
    success := h.outputs.map (·.name), failure := h.failure
    resultDefaults := h.outputs.filterMap (·.defaultValue?)
    clearSuccess := cleanup (h.outputs.map (·.name)), clearFailure := cleanup h.failure
    declaration := h.declaration.header
    inputGroups := h.inputGroups, headers := h.headers
    openings := h.bindings
    readOnly := Schema.readOnlyNames h.inputs
  }

def normalizeBody (path : String) (ts : Array Token) : Except String (Array Token) := do
  Updates.expand path (← ColumnTest.expand path ts)

/-- Discover shadowing and qualified inputs before a stored callable
    supplies any missing types. Only names survive this first read. -/
def provisionalHeader (path : String) (scope : HeaderScope) (fn : Token) (params : Array Token) :=
  let defaults := {scope.defaults with defaultType := scope.defaults.defaultType <|> some "vacant"}
  localHeader path none {scope with defaults} fn "local_fn" params

namespace InputGroup

/-- Match just the parameter prefix. Remaining record fields, views and
    methods are handled by the ordinary selector parser. -/
def member? (groups : Source.InputGroups) (ts : Array Token) (i : Nat) (key : String) :
    Option (String × String × Nat) :=
  if let some name := groups.members[key]? then some (name,key,i)
  else if _h : i+1 < ts.size then
    if ts[i]!.text == "." then member? groups ts (i+2) (key ++ "." ++ ts[i+1]!.text) else none
  else none
termination_by ts.size - i

/-- Keep a local procedure intact until its input types and inherited
    groups are known. Its own reader handles any procedures nested in it. -/
private def outerScope (braced : Bool) (ts : Array Token) : Array Bool := Id.run do
  let mut visible := Array.mkEmpty ts.size
  let mut level := 0
  let mut body := 0
  let mut outer : Option Nat := none
  for i in [:ts.size] do
    let token := ts[i]!
    if braced then
      if token.text == "{" then level := level + 1
      else if token.text == "}" then level := level - 1
    else if i == 0 || !Calls.sameLine ts i (i-1) then level := token.column
    if i < body || outer.any (· < level) then
      visible := visible.push false
      continue
    outer := none
    if token.text == "fn" && i > 0 && ["=",":=","move"].contains ts[i-1]!.text then
      let boundary := if braced then Calls.through ts.size (fun j => !["{",";","<eof>"].contains ts[j]!.text) (i+1)
              else (Layout.scan ts token.line false (i+1) false).1
      let follows := ts[boundary]?.any fun t =>
        if braced then t.text == "{" else t.text != "<eof>" && level < t.column
      if Layout.Line.functionBody (ts.extract i boundary) 0 follows then
        body := boundary
        outer := some level
    visible := visible.push true
  return visible

/-- The last body token is the parser's end marker. -/
def write (path : String) (scopes : Nat → Source.InputGroups) (ts : Array Token) (i : Nat)
    (out : Array Token) : Except String (Array Token) := do
  if h : i+1 < ts.size then
    let groups := scopes i
    let t := ts[i]
    let prev := if i == 0 then "" else ts[i-1]!.text
    if ![".","::"].contains prev && !operandLabelAt ts i then
      if groups.widths.contains t.text then
        if let some (name,key,stop) := member? groups ts (i+1) t.text then
          let role := if ts[stop]?.any (·.text == ".") then t.role else .groupInput key
          let value := {t with text := name, role, width := t.widthThrough ts[stop-1]!}
          return ← write path scopes ts (max stop (i+1)) (out.push value)
        -- An unmatched qualifier can name an import in this scope.
        unless prev == ".." || [":","."].contains ts[i+1].text do
          failAt path t.toSite "S_SIGNATURE" s!"select or forward an input of '{t.text}'"
      if let some p := groups.paths[t.text]? then
        let name := ".".intercalate p
        failAt path t.toSite "S_SIGNATURE" s!"input '{name}' needs its qualified spelling"
    return ← write path scopes ts (i+1) (out.push t)
  else return out.push ts.back!
termination_by ts.size - i
decreasing_by all_goals omega

def bind (path : String) (h : Header) (ts : Array Token) (braced := false) :=
  if ts.isEmpty || h.inputGroups.widths.isEmpty then .ok ts
  else if ts.any (·.text == "fn") then
    let visible := outerScope braced ts
    write path (fun i => if visible[i]! then h.inputGroups else {}) ts 0 (Array.mkEmpty ts.size)
  else write path (fun _ => h.inputGroups) ts 0 (Array.mkEmpty ts.size)

end InputGroup

def prepareBody (path : String) (tokens : Array Token) (tables : Family.Scope) (names : List CodeSelection) (h : Header := default) :
    Except String ScopedBody := do
  let (groups,scopedBody) ← CodeScope.read path tokens tables.codes names
  let expanded ← expandStatic tables path (placeCalls scopedBody)
  let qualified ← CodeScope.resolve path groups (← InputGroup.bind path h (selectPaths expanded))
  let result ← normalizeBody path (← Layout.read path (markedInputs qualified) tables.codes)
  return ⟨result,CodeScope.symbols groups result⟩

def Header.expressionBody (h : Header) (path : String) (tables : Family.Scope := {}) : Except String ScopedBody := do
  let s := h.expression[0]!.toSite
  let body := #[s.token "return"] ++ h.expression
  prepareBody path (body.push (s.token "<eof>")) tables h.codeNames h

/-- A static binder may still supply a private selector. Keep its
    authored name available until that expansion is complete. -/
def markedName (t : Token) (marks : LocalMarks) (defer : Bool) : Token := Id.run do
  if marks.isEmpty then return t
  if let [(0,mark)] := marks then
    if mark.width == t.text.length then
      match mark.use with
      | .place => return {t with text := privateSymbol t.text}
      | .label key => return {t with text := privateSymbol t.text,role := .spelling key}
      | .member key =>
        return if defer then {t with text := key,role := .member (privateSymbol t.text)}
               else {t with text := key}
  return RowBinding.compose t (marks.map fun (off,m) => (off,m.width)) id fun name => (privateSymbol name,true)

def privateTokens (sites : Array RowOrigin) (ts : Array Token) (defer := false) : Array Token :=
  if sites.isEmpty then ts else ts.map fun t =>
    markedName t ((sites[t.line-1]?.map (·.privateMarks t.column t.text)).getD []) defer

def bodyTables (tables : Family.Scope) (sites : Array RowOrigin) : Family.Scope :=
  {tables with sites}

def Header.body (h : Header) (path source : String) (firstLine : Nat) (tables : Family.Scope := {})
    (sites : Array RowOrigin := #[]) : Except String ScopedBody := do
  let tokens ← lexFrame path source firstLine
  if h.expression.isEmpty then prepareBody path (privateTokens sites tokens true) (bodyTables tables sites) h.codeNames h
  else if _extra : tokens.size > 1 then
    failAt path tokens[0].toSite "S_SYNTAX" "unexpected indented text after an inline body"
  else h.expressionBody path (bodyTables tables sites)

end Vive.Surface.Frame.Logical
