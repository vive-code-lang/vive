-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Traversal
import Vive.Surface.Frame.Body
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Logical.Inputs
import Vive.Surface.Frame.Logical.CodeScope
import Vive.Surface.Frame.Logical.Static
import Vive.Surface.Frame.Logical.Updates
import Vive.Surface.Frame.Logical.ColumnTest
import Vive.Surface.Frame.Logical.SetList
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
      if first.column < level then align path first above rest (out.push (first.toSite.token "<dedent>"))
      else mismatch
    | [] => mismatch
where
  mismatch := failAt path first.toSite "S_SYNTAX" s!"inconsistent indentation, align this statement at column {level}"

abbrev scan := Rows.scan

abbrev scan_progress := @Rows.scan_progress

def finish (eof : Token) (parents : List Nat) (out : Array Token) :=
  let close := eof.toSite.token "<dedent>"
  let out := parents.foldl (fun xs _ => xs.push close) out
  (out.push close).push eof

def Ending.opens : Ending → Bool
  | .block _ | .binding _ => true
  | _ => false

/-- `Family::field[i]` indexes a column. Its bracket cannot start
    a type count, though the index can contain a layout query. -/
private def hasCount (ts : Array Token) : Bool := Id.run do
  for h : i in [:ts.size] do
    let text := ts[i].text
    if text == "[" then
      if i < 2 || ts[i-2]!.text != "::" then return true
    else if Rows.arrayHead text then return true
  return false

/-- Evaluate a count before column references become value indexes. -/
def typeCounts (path : String) (codes : Codes) (ts : Array Token) (indented : Bool) (kind : RowKind) : Except String (Array Token) :=
  if !hasCount ts then .ok ts else
  Dimension.substitute ts (RowBinding.typedCounts ts indented (kind := kind)) (Dimension.readAt path codes)

/-- A statement arm can use an unqualified bracket count after its arrow. -/
def armQuery (line : Array Token) (kind : RowKind) :=
  kind == .arm && !(RowBinding.layoutTypes line kind).isEmpty

/-- Resolve any family labels, and require a deeper child for a block
    header. The pending delimiter still carries the header's location. -/
def render (path : String) (tokens : Array Token) (codes : Codes) (start stop : Nat)
    (qualified : Bool) (kind : RowKind) : Except String Emission := do
  let indented := stop+1 < tokens.size && tokens[stop]!.column > tokens[start]!.column
  let line := tokens.extract start stop
  let input := if qualified || armQuery line kind then
      typeCounts path codes line indented kind >>= codes.resolve path
    else .ok line
  let line ← input
  let emission ← emit path (placeInlineCall line kind) indented kind
  if emission.ending.opens && !indented then
    let first := line[0]!
    return ← failAt path first.toSite "S_SYNTAX"
      s!"expected an indented block after '{first.text}', start its body beyond column {first.column}"
  return emission

def boundary (head : Token) (out : Array Token) :=
  if head.text == "\n" then out else out.push head

abbrev MatchStack := List (Nat × RowKind)

def armsAt (column : Nat) : MatchStack → MatchStack
  | [] => []
  | frame :: rest => if frame.1 > column then armsAt column rest else frame :: rest

@[inline] def rowKind (column : Nat) : MatchStack → RowKind
  | (c,k) :: _ => if c == column then k else .statement
  | _ => .statement

def enter (e : Emission) (level : Nat) (stack : MatchStack) :=
  if !e.ending.opens then stack
  else if Line.valueHeader e.tokens then (level,.valueArm) :: stack
  else if Line.word e.tokens 0 "match" then (level,.arm) :: stack
  else stack

/-- Mark block boundaries from consecutive lines. A generated line
    break closes nested indentation without introducing a scope. -/
def walk (path : String) (tokens : Array Token) (codes : Codes)
    (pos level : Nat) (parents : List Nat) (arms : MatchStack) (out : Array Token) : Except String (Array Token) := do
  if active : pos+1 < tokens.size then
    let head := tokens[pos]
    let (out,parents) ← align path head level parents out
    let arms := armsAt head.column arms
    if head.text == "<indent>" || head.text == "<dedent>" || head.text == "\n" then
      walk path tokens codes (pos+1) head.column parents arms (boundary head out)
    else
      have progress : pos < (scan tokens tokens[pos].line true pos false).1 := scan_progress active
      let row := scan tokens head.line true pos false
      let stop := row.1
      let emission ← render path tokens codes pos stop row.2 (rowKind head.column arms)
      let level := if emission.ending.opens then tokens[stop]!.column else head.column
      let parents := if emission.ending.opens then head.column :: parents else parents
      walk path tokens codes stop level parents (enter emission level arms) (emission.write out)
  else return finish tokens.back! parents out
termination_by tokens.size-pos
decreasing_by all_goals omega

def read (path : String) (tokens : Array Token) (codes : Codes) : Except String (Array Token) :=
  let first := tokens[0]!
  walk path tokens codes 0 first.column [] [] #[first.toSite.token "<indent>"]

end Layout

/-- An explicitly named formal or selected field keeps its spelling when a
    header opens an entire record. Two implicit names still need a selection. -/
def Header.bindings (h : Header) : List PlaceBinding := Id.run do
  let openings := h.inputs.filterMap (·.opening?)
  unless openings.any (fun b => b.names matches .fields [] _) do return openings
  let formals := h.declaration.procedure.get!.frame.formals.map (·.name)
  let selected := openings.flatMap fun b => match b.names with
    | .alias name => [name.text]
    | .fields names _ => names.map Prod.fst
    | .remaining _ => []
  let bound := Std.HashSet.ofList (formals ++ selected ++ h.declaration.sourceSlots.map Prod.snd)
  return openings.map fun b =>
    if b.names matches .fields [] _ then {b with names := .remaining bound} else b

def Header.exits (h : Header) (arithmetic : ArithmeticMode := h.arithmetic)
    (qualifier := h.qualifier) : LogicalExits :=
  let claimed := h.inputs.filter (·.mode == "take")
  let cleanup := fun (fields : List String) =>
    claimed.filter (fun p => !fields.contains p.name) |>.map (·.name)
  { qualifier,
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
    if ts[i]!.text == "." then member? groups ts (i+2) (key ++ "." ++ ts[i+1]!.unquoted.text) else none
  else none
termination_by ts.size - i

/-- Keep a local procedure intact until its input types and inherited
    groups are known. Its own reader handles any procedures nested in it. -/
private def outerScope (normalized : Bool) (ts : Array Token) : Array Bool := Id.run do
  let mut visible := Array.mkEmpty ts.size
  let mut level := 0
  let mut body := 0
  let mut outer : Option Nat := none
  for i in [:ts.size] do
    let token := ts[i]!
    if normalized then
      if token.text == "<indent>" then level := level + 1
      else if token.text == "<dedent>" then level := level - 1
    else if i == 0 || !Calls.sameLine ts i (i-1) then level := token.column
    if i < body || outer.any (· < level) then
      visible := visible.push false
      continue
    outer := none
    if token.text == "fn" && i > 0 && ["=",":=","move"].contains ts[i-1]!.text then
      let boundary := if normalized then Calls.through ts.size (fun j => !["<indent>",";","<eof>"].contains ts[j]!.text) (i+1)
              else (Layout.scan ts token.line false (i+1) false).1
      let follows := ts[boundary]?.any fun t =>
        if normalized then t.text == "<indent>" else t.text != "<eof>" && level < t.column
      if Layout.Line.functionBody (ts.extract i boundary) 0 follows then
        body := boundary
        outer := some level
    visible := visible.push true
  return visible

/-- A local worker's own group can hide a fragment place with the
    same spelling. A caller group requires a supplied qualifier. -/
def qualifier? (groups : Source.InputGroups) (available : Token → Bool) (ts : Array Token)
    (i : Nat) : Option String := do
  let t := ts[i]!
  let label := t.placeKey.unquoted
  guard (groups.widths.contains label.text && available label)
  if ts[i+1]?.any (accessPrefix t.text ·.text) then
    guard (i > 0 && ts[i-1]!.text == "..")
  return label.text

/-- Keep keywords executable and protect recovered labels such as `true`. -/
def named (t : Token) (root : String) : Token :=
  let text := if t.text == root then root else "`" ++ root ++ "`"
  {t with text, role := .groupInput root}

/-- A grouped slot replaces the qualifier and member. A whole-place mark
    or splice offsets into the qualifier would misname that longer path. -/
private def keepsReceiver (t : Token) :=
  !Identifier.privateName t.text && !(t.role matches .ordinary | .privateWord .. | .composed ..)

/-- The last body token is the parser's end marker. -/
def write (path : String) (available : Token → Bool) (scopes : Nat → Source.InputGroups) (ts : Array Token) (i : Nat)
    (out : Array Token) (depth := 0) : Except String (Array Token) := do
  if h : i+1 < ts.size then
    let groups := scopes i
    let t := ts[i]
    let prev := if i == 0 then "" else ts[i-1]!.text
    if ![".","::"].contains prev && !operandLabelAt ts i then
      if let some root := qualifier? groups available ts i then
        if let some (name,key,stop) := member? groups ts (i+1) root then
          -- A dotted selection contains no parentheses of its own.
          let last := ts[stop-1]!
          unless depth != 0 || t.line == last.line do
            failAt path t.toSite "S_SIGNATURE" "enclose a continued input selection in parentheses"
          let role := if ts[stop]?.any (·.text == ".") && keepsReceiver t then t.role else .groupInput key
          let value := ({t with text := name, role} : Token).through last
          return ← write path available scopes ts (max stop (i+1)) (out.push value) depth
        if Identifier.privateName t.placeKey.text then
          return ← write path available scopes ts (i+1) (out.push (named t root)) depth
    return ← write path available scopes ts (i+1) (out.push t) (Rows.depthAfter t.text depth)
  else return out.push ts.back!
termination_by ts.size - i
decreasing_by all_goals omega

def bind (path : String) (groups : Source.InputGroups) (ts : Array Token) (normalized := false)
    (available : Token → Bool := fun _ => true) :=
  if ts.isEmpty || groups.widths.isEmpty then .ok ts
  else if ts.any (·.text == "fn") then
    let visible := outerScope normalized ts
    write path available (fun i => if visible[i]! then groups else {}) ts 0 (Array.mkEmpty ts.size)
  else write path available (fun _ => groups) ts 0 (Array.mkEmpty ts.size)

/-- A bare qualifier in a statement fragment cannot select a caller group. -/
def available (sites : Array RowOrigin) : Token → Bool :=
  if sites.isEmpty then fun _ => true else ({bodySites := sites} : Callables).placeVisible

end InputGroup

/-- Resolve grouped fields and computed names before reading call operands. -/
@[inline] def qualifyOperands (path : String) (codes : Codes) (groups : Source.InputGroups)
    (available : Token → Bool) (ts : Array Token) : Except String (Array Token) := do
  let ts ← InputGroup.bind path groups ts false available
  return markedInputs (← CodeScope.resolve path codes ts)

/-- Declaration expansion renders a typed constant as source. Recover
    its single operand when the complete cast came from one insertion.
    A cast written around a supplied name stays an expression. -/
def insertedInteger? (sites : Array RowOrigin) (ts : Array Token) (i : Nat) : Option (String × Nat) := do
  let t := ts[i]!
  guard (t.text == "(" || ts[i+1]!.text == "(")
  let row ← sites[t.sourceLine-1]?
  let inside := fun (k : Token) => Replacement.read row.changes row.cache (k.sourceColumn-1)
    false fun _ _ offset => t.sourceColumn + offset == k.sourceColumn
  guard (inside t)
  let stop := Calls.through (ts.size-1) (fun j =>
    let u := ts[j]!
    t.line == u.line && ts[j-1]!.endColumn == u.column && inside u) (i+1)
  guard (stop > i+1)
  let text := String.join ((ts.extract i stop).toList.map (·.text))
  guard (primitiveCell? text).isSome
  return (text,stop-(i+1))

/-- Keep the original stream until a supplied integer changes it. -/
def collectIntegers (sites : Array RowOrigin) (ts : Array Token) (i : Nat) (members : Bool) (out : Array Token) : Array Token :=
  if h : i+1 < ts.size then
    let t := ts[i]
    match if members then insertedInteger? sites ts i else none with
    | none =>
      let list := t.text == "[" || (members && !(t.text matches "(" | "]" | ","))
      collectIntegers sites ts (i+1) list (if out.isEmpty then out else out.push t)
    | some (text,more) =>
      let prior := if out.isEmpty then ts.extract 0 i else out
      collectIntegers sites ts (i+1+more) members (prior.push {t with text, width := text.length})
  else if out.isEmpty then ts else out.push ts.back!
termination_by ts.size-i

def suppliedIntegers (sites : Array RowOrigin) (ts : Array Token) :=
  if sites.isEmpty then ts else collectIntegers sites ts 0 false #[]

private def quotedName (t : Token) :=
  Template.suppliedQuote t ||
    (t.role matches .composed _ | .ordinary) && (Template.nameChar t.text.front || t.text.front == '`') &&
      t.text.contains '`'

/-- Once every static header has selected its input, a quoted component
    contributes its letters to a longer name. A whole quote still names
    the protected input. Move retained marks with their components. -/
def renderedName (t : Token) : Token :=
  if !quotedName t then t else
    let letters := fun (s : String) => s.replace "`" ""
    let name := letters t.text
    if name == Source.memberName t.text || !Identifier.valid name true then t else
      if let .composed marks := t.role then
        RowBinding.compose t marks letters fun _ _ value => (letters value,true)
      else {t with text := name}

def renderedNames (ts : Array Token) :=
  if ts.any quotedName then
    match ts.back? with
    | none => ts
    | some marker => ((rowTemplate ts.pop).map renderedName).push marker
  else ts

def prepareBody (path : String) (tokens : Array Token) (tables : Family.Scope) (h : Header := default)
    (available := InputGroup.available tables.sites) : Except String (Array Token) := do
  let expanded ← expandStatic tables path (placeCalls (suppliedIntegers tables.sites tokens))
  let ts := SetList.delimit (renderedNames expanded)
  let qualified ← qualifyOperands path tables.codes h.inputGroups available (selectPaths ts)
  normalizeBody path (← Layout.read path qualified tables.codes)

def Header.expressionBody (h : Header) (path : String) (tables : Family.Scope := {})
    (available := InputGroup.available tables.sites) : Except String (Array Token) := do
  let s := h.expression[0]!.toSite
  let body := #[s.token "return"] ++ h.expression
  prepareBody path (body.push (s.token "<eof>")) tables h available

private def statementWords : Std.HashSet String :=
  Calls.reserved.insertMany ["then","or","try","invoke","isolated","permit","fn","move","as"]

def contextual (key : String) := Surface.reserved key || statementWords.contains key

/-- Preserve embedded selections when substitution has already
    combined the input and its neighbors in one token. -/
def suppliedParts (sites : Array RowOrigin) (t : Token) : LocalMarks := Id.run do
  unless t.role matches .ordinary do return []
  let some row := sites[t.sourceLine-1]? | return []
  if row.fragment.isNone || row.changes.isEmpty || !holeStart t.text then return []
  let parts := row.holesAt t.sourceColumn t.text (row.token t.sourceColumn)
  return parts.filter (fun (p : Nat × LocalMark) => p.2.spelling?.isSome || p.1+p.2.width ≤ t.text.length)

def suppliedHole (sites : Array RowOrigin) (t : Token) :=
  let parts := suppliedParts sites t
  if parts.isEmpty then t else {t with role := .composed parts}

/-- Rendering a private root can change its width. Carry intervening
    supplied pieces to the corresponding positions in the result. -/
private def mix (literal : Nat → String → Bool) (raw made holes : LocalMarks) (old new : Nat) : LocalMarks :=
  let shift := fun (p : Nat × LocalMark) => (new+(p.1-old),p.2)
  match raw, made with
  | (i,m)::before, (j,n)::after_ =>
    let left := holes.takeWhile fun (p,s) => p+s.width <= i
    let right := holes.dropWhile fun (p,_) => p < i+m.width
    -- A private mark and a forwarded hole can cover the same span.
    -- Keep a bare exact input bare. A quoted input retains its spelling.
    let n := match holes.lookup i with
      | some h => {n with pending? := h.pending? <|> n.pending?,
                           spelling? := n.spelling?.filter fun k => h.spelling?.isSome || literal i k}
      | none => n
    left.map shift ++ (j,n) :: mix literal before after_ right (i+m.width) (j+n.width)
  | _,_ => holes.map shift

def withParts (t : Token) (raw holes : LocalMarks) (sites : Array RowOrigin := #[]) :=
  if holes.isEmpty then t else
    let parts := match t.role with
      | .composed pending =>
        let literal := fun i => RowBinding.protectedLiteral sites {t with sourceColumn := t.sourceColumn+i}
        mix literal raw pending holes 0 0
      | _ => holes
    {t with role := .composed parts}

def markedName (t : Token) (marks : LocalMarks) (sites : Array RowOrigin := #[]) : Token := Id.run do
  if marks.isEmpty then return suppliedHole sites t
  let compose := fun (_ : Unit) =>
    withParts (RowBinding.compose t marks id fun _ _ name => (privateSymbol name,true)) marks (suppliedParts sites t) sites
  if let [(0,mark)] := marks then
    let whole := mark.width == t.text.length && (mark.spelling?.isNone || !RowBinding.interpolated sites t)
    let place := if whole then mark.token t else compose ()
    if let some key := mark.word? t.text then
      if contextual key && (mark.width != t.text.length || whole && (suppliedParts sites t).isEmpty) then
        return {t with text := key,role := .privateWord place.text}
    return place
  return compose ()

/-- A hidden argument replays the same selections as its written
    name, including a braced selection supplied by an earlier caller. -/
def markedInput (t : Token) (marks holes : LocalMarks) : Token := Id.run do
  let name := markedName t marks
  let place := name.placeKey
  if let some m := holes.lookup 0 then
    if m.spelling?.isSome && m.width == t.text.length then
      return {place with role := .composed [(0,{m with width := place.text.length})]}
  let parts := holes.reverse.filter (fun (p : Nat × LocalMark) => p.2.spelling?.isSome || p.2.width < t.text.length)
  if parts.isEmpty then return name else return withParts place marks parts

def privateTokens (sites : Array RowOrigin) (ts : Array Token) : Array Token :=
  if sites.isEmpty then ts else ts.map fun t =>
    markedName t ((sites[t.line-1]?.map (·.privateMarks t.column t.text)).getD []) sites

def bodyTables (tables : Family.Scope) (sites : Array RowOrigin) : Family.Scope :=
  {tables with sites}

def Header.body (h : Header) (path source : String) (firstLine : Nat) (tables : Family.Scope := {})
    (sites : Array RowOrigin := #[]) : Except String (Array Token) := do
  let tokens ← lex path source firstLine
  if h.expression.isEmpty then prepareBody path (privateTokens sites tokens) (bodyTables tables sites) h
  else if _extra : tokens.size > 1 then
    failAt path tokens[0].toSite "S_SYNTAX" "unexpected indented text after an inline body"
  else h.expressionBody path (bodyTables tables sites)

end Vive.Surface.Frame.Logical
