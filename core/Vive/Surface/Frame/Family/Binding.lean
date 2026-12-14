-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Family.StaticWord
import Vive.Surface.Frame.Logical.Parameters
import Vive.Surface.Frame.Substitution
import Vive.Surface.Column
import Vive.Text.Scan

/-! Substitute one static row into a token sequence. A nested binder can
    shadow its enclosing name while its selector still sees that name. -/
namespace Vive.Surface.Frame

/-- A finite initializer, positional constructor or call can select
    its entire operand list. A subscript is still an ordinary expression. -/
def elementClose? (ts : Array Token) (i : Nat) : Option String := do
  guard (i > 0 && ts[i]!.text == "static" && ts[i+1]?.any (·.text == "for"))
  let opening := ts[i-1]!
  if opening.text == "[" then
    guard (i == 1 || ts[i-2]!.line != opening.line ||
      ["=",":=","=>","return","fail","then","else","(","[",",",":"].contains ts[i-2]!.text || Column.selected ts (i-1))
    return "]"
  guard (opening.text == "(" && i ≥ 2)
  let head := ts[i-2]!.text
  guard (head == "." || Template.adjacent ts (i-2) && (Identifier.valid head || privateName head || head == ">"))
  return ")"

def LocalMark.token (m : LocalMark) (t : Token) :=
  {t with text := privateSymbol t.text, role := m.spelling?.elim t.role .spelling}

namespace RowBinding

structure Scope where
  column : Nat
  selector : Nat
  body : Nat
  outer : Substitution.Bindings
  inner : Substitution.Bindings
  end? : Option Nat
  depth : Nat
  workerTypes? : Option (List Nat) := none

private def selectorEnd (ts : Array Token) (start : Nat) :=
  match ts[start]?.map (·.text) with
  | some "[" => Template.bracketEnd ts start 0
  | _ => (Family.Range.dots? ts start).elim (start+1) fun dots => Family.Range.next ts (dots+1)

/-- An explicit brace binding has priority over the fallback to
    a bare name. Constants and loop parameters share this rule. -/
private def overlaps (env : Substitution.Bindings) (key : String) :=
  env.contains key || key.startsWith "{" && (Family.explicit? env (Family.unbraced key)).isSome

private def shadow (env : Substitution.Bindings) (name : String) :=
  if name.startsWith "{" then env.insert name name else env.erase name

/-- The selector reads the outer row. Only binders that overlap with
    that row need a scope during this substitution. -/
private def nestedScope (ts : Array Token) (i : Nat) (outer : Substitution.Bindings) : Option Scope := do
  let keyword ← ts[i+1]?
  if FamilyDirective.operation ts i == "let" then
    let (key,s) ← (StaticWord.binder "" ts i).toOption
    guard (overlaps outer key)
    return ⟨ts[i]!.column-1,s.pos,StaticWord.lineEnd ts ts[i]!.line s.pos,outer,shadow outer key,none,0,none⟩
  guard (keyword.text == "for" || keyword.text == "expand")
  let (head,s) ← (Pass.finish (Family.binders true <* expect "in") {path := "", tokens := ts, pos := i+2}).toOption
  let names := head.names.filter (overlaps outer)
  guard (!names.isEmpty)
  let inner := names.foldl shadow outer
  let stop := (elementClose? ts i).bind fun close => elementEnd? ts s.pos [close]
  return ⟨ts[i]!.column,s.pos,selectorEnd ts s.pos,outer,inner,stop,0,none⟩

def interpolated (sources : Array RowOrigin) (t : Token) :=
  sources[t.sourceLine-1]?.any fun row =>
    Replacement.lookup row.changes (t.sourceColumn-1) false fun first _ _ =>
      row.fragment.any fun origin => (origin.source.drop first).front == '{'

/-- A static value can cross many later workers. Read the full
    signature only if the row can shadow one of its names. -/
private def overlapsWorker (ts : Array Token) (head : Nat) (env : Substitution.Bindings) : Bool := Id.run do
  let line := ts[head]!.line
  let mut depth := 0
  for j in [head+1:ts.size] do
    let t := ts[j]!
    if t.line != line then return depth != 0 || Logical.Rows.continued ts j
    let mark := Logical.Rows.singleByte t.text
    if mark == Lexer.ascii '(' || mark == Lexer.ascii ')' || mark == Lexer.ascii ':' || mark == Lexer.ascii ',' then
      depth := Logical.Rows.depthAfter t.text depth
    else
      if t.text == "=>" then return false
      if t.text.front == '`' || env.contains t.placeKey.text then return true
  return false

private def workerHead? (ts : Array Token) (i : Nat) (env : Substitution.Bindings) : Option Nat := do
  let word := bindName env (← ts[i+1]?).text
  if word == "fn" then return i+1
  guard (word == "move" && ts[i+2]?.any (fun t => bindName env t.text == "fn"))
  return i+2

@[inline] private def workerExtent (ts : Array Token) (i head : Nat) :=
  let start := i - Logical.Calls.through i (fun j => ts[i-1-j]!.line == ts[i]!.line) 0
  let column := ts[start]!.column
  let stop := Logical.Rows.stop ts head ts.size
  (column,stop,ts[stop]?.any (·.column > column))

/-- Names written in a worker head bind before selecting a static row.
    A type annotation and an explicit interpolation still see the row. -/
private def workerScope (sources : Array RowOrigin) (ts : Array Token) (i : Nat) (outer : Substitution.Bindings) : Option Scope := do
  let head ← workerHead? ts i outer
  guard (overlapsWorker ts head outer)
  let (column,stop,nested) := workerExtent ts i head
  let row := (ts.extract head stop).push (ts[head]!.toSite.token "<eof>")
  let (roles,annotations) ← Logical.workerHeader? row 0 nested
  let names := roles.filterMap fun t =>
    let name := t.placeKey.text
    if outer.contains name && !name.contains '{' && !interpolated sources t then some name else none
  guard (!names.isEmpty)
  let inner := names.foldl (fun (env : Substitution.Bindings) name =>
    let key := "{" ++ name ++ "}"
    let env := env.erase name
    if env.contains key then env else env.insert key (outer.getD name name)) outer
  return ⟨column,head,head+1,outer,inner,none,0,some (annotations.map (· + head))⟩

/-- A matching delimiter ends an inline selection. An indented scope
    ends only at the beginning of a logical row. -/
def active (ts : Array Token) (i : Nat) (t : Token) : List Scope → List Scope
  | [] => []
  | stack@(s :: rest) =>
    match s.end? with
    | some stop => if stop == i then active ts i t rest else stack
    | none =>
      if s.depth == 0 && i >= s.body && t.column <= s.column && t.line != ts[i-1]!.line then
        active ts i t rest
      else
        let depth := Logical.Rows.depthAfter t.text s.depth
        if depth == s.depth then stack else {s with depth} :: rest

/-- A selector reads the enclosing names. The body reads the shadowed
    bindings until the first dedent or closing delimiter. -/
@[inline] def step (ts : Array Token) (outer : Substitution.Bindings)
    (stack : List Scope) (i : Nat) (t : Token) (sources : Array RowOrigin := #[]) : Substitution.Bindings × List Scope :=
  let live := if stack.isEmpty then [] else active ts i t stack
  let env := match live with
    | [] => outer
    | s::_ =>
      if i >= s.body then
        if s.workerTypes?.any (fun types => types.contains i || interpolated sources t) then s.outer else s.inner
      else if i >= s.selector then s.outer
      else if ts[i-1]!.text == "{" then {} else s.inner
  let next := if t.text == "static" && !env.isEmpty then
      (nestedScope ts i env).elim live (· :: live)
    else if t.text == ":=" && !env.isEmpty then
      (workerScope sources ts i env).elim live (· :: live)
    else live
  (env,next)

/-- Move a whole physical line by the same amount. A continuation
    starting near the left margin may have less indentation to remove. -/
def dedentFrom (ts : Array Token) (removed i prior : Nat) (out : Array Token) :=
  if h : i < ts.size then
    let t := ts[i]
    let shift := if i != 0 && ts[i-1].line == t.line then prior else min removed (t.column-1)
    let next := if shift == 0 then t else {t with column := t.column-shift}
    dedentFrom ts removed (i+1) shift (out.push next)
  else out
termination_by ts.size-i

def dedent (ts : Array Token) (removed : Nat) :=
  if removed == 0 then ts else dedentFrom ts removed 0 0 (Array.mkEmpty ts.size)

/-- Render the holes in source order. Unbound private names keep their
    new positions for the next static row. Inserted text is never rescanned. -/
@[specialize] def compose (t : Token) (holes : LocalMarks)
    (plain : String → String) (slot : String → String × Bool) : Token := Id.run do
  let mut pos := 0
  let mut text := ""
  let mut pending := []
  for (start,mark) in holes do
    let src := t.text.toSubstring.drop pos
    text := text ++ plain (src.take (start-pos)).toString
    let (value,keep) := slot (((src.drop (start-pos)).take mark.width).toString)
    if keep then pending := (text.length,{mark with width := value.length}) :: pending
    text := text ++ value
    pos := start+mark.width
  let role := if pending.isEmpty then .ordinary else .composed pending.reverse
  return {t with role,text := text ++ plain (t.text.drop pos)}

def composed (env : Substitution.Bindings) (t : Token) (holes : LocalMarks) :=
  compose t holes (fun part => if part.contains '{' then Substitution.text part env else part)
    (fun key => (Substitution.interpolation env key).elim (key,true) (fun value => (value,false)))

def firstKey (env : Substitution.Bindings) (t : Token) :=
  match t.role with
  | .composed ((0,m) :: _) => if env.contains t.text then t.text else "{" ++ t.text.take m.width ++ "}"
  | .privateWord key => key
  | _ => t.text

/-- A private place keeps its keyword spelling until its own binding
    supplies a value. An unrelated caller binding cannot substitute it. -/
@[inline] def bound? (env : Substitution.Bindings) (t : Token) : Option Token :=
  match t.role with
  | .privateWord key => env[key]?.map fun text => {t with text,role := .ordinary}
  | _ =>
    let text := bindName env t.text
    if text == t.text then none else some {t with text}

@[inline] def token (env : Substitution.Bindings) (t : Token) :=
  match t.role with
  | .composed parts =>
    -- An inner directive can bind the complete name built by an outer row.
    match env[t.text]? with
    | some text => {t with text,role := .ordinary}
    | none => composed env t parts
  | _ => (bound? env t).getD t

/-- Static bodies omit the sentinel expected by the declaration reader. -/
private def localInBody (env : Substitution.Bindings) (ts : Array Token) (i : Nat) :=
  let line := ts[i]!.line
  let first := i - Logical.Calls.through i (fun j => ts[i-1-j]!.line == line) 0
  let last := Logical.Calls.through ts.size (fun j => ts[j]!.line == line) (i+1)
  let row := (ts.extract first last).push (ts[i]!.toSite.token "<eof>")
  localLabel row (i-first) fun j => (j+1,(token env row[j]!).text)

@[specialize] private def staticHeader (ts : Array Token) (read : Token → Token) : Nat → Bool
  | 0 => false
  | j+1 =>
    let head := read ts[j]!
    Logical.Calls.loopHead head (ts[j+1]?.map read) || head.text != "in" && staticHeader ts read j

/-- A private slot may come from a bare or a protected column. A quoted
    operand selects the slot only when the supplying fragment bound that
    spelling. A forwarded name may have an earlier supplier than this row. -/
def protectedLiteral (sources : Array RowOrigin) (t : Token) (key : String) :=
  key.front == '`' && !sources[t.sourceLine-1]?.any fun row =>
    match (row.owner? t.sourceColumn).bind (·.inputs?) with
    | some owner => (owner.find? key).isSome
    | none => row.fragment.any (·.keys.contains key)

/-- Only an exactly quoted key can supply a quoted root after `in`. A label
    precedes a single colon. In `fn:Sig:T`, Sig names a signature. -/
def memberSite (sources : Array RowOrigin) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) :=
  let after := i > 0 && match ts[i-1]!.text with
    | "." | "::" => true
    | "in" =>
      let name := ts[i]!.operandName.text
      protectedLiteral sources ts[i]! name && !env.contains name &&
      (Family.Range.dots? ts i).isNone && staticHeader ts id (i-1)
    | _ => false
  after || (ts[i+1]?.any (·.text == ":") &&
    !(i > 0 && (Substitution.procedureHead ts[i-1]!.text || ts[i-1]!.text == ":")) && !localInBody env ts i)

/-- Raw expansion can already have replaced an explicit hole by the
    name of a surrounding binder. Preserve that substitution across
    the later statement expansion, even when the two names agree. -/
def literal (sources : Array RowOrigin) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token) :=
  t.isDelimiter || !(t.role matches .composed _) && !t.text.contains '{' && memberSite sources env ts i && match t.role with
  | .spelling _ => !interpolated sources t
  | _ => !privateName t.text && !sources[t.sourceLine-1]?.any fun row =>
    Replacement.supplied row.changes (t.sourceColumn-1)

/-- The first part of a name supplies its scope. In `{provider}_read`
    that is the selected cell, in `read_{kind}` it is the template. -/
def locate (sites : RowSites) (env : Substitution.Bindings) (source t : Token) : Token := Id.run do
  if sites.isNone && source.text != ".." then return t
  let key := firstKey env source
  if roleMarker key && key == t.text then
    let cells := env.toList.map fun (name,value) => (name,value,sites.get? name)
    return {t with role := t.role.recordRange (.select cells)}
  let braced := key.front == '{'
  let key := if braced then
      let stem := (key.drop 1).takeWhile (· != '}')
      let hole := "{" ++ stem ++ "}"
      if env.contains hole then hole else stem
    else key
  let some name := env[key]? | return t
  if !braced && name != t.text then return t
  let some origin := sites.get? key | return t
  let role := if braced && name != t.text then t.role else
    match origin.role with
    | .privateWord key => .privateWord key
    -- A private root keeps the label without transferring a constructor name.
    | .spelling name => .composed [(0,⟨t.text.length,some name⟩)]
    | .catalog place cell => .catalog place cell (origin.indices?.getD [])
    | .ordinary => origin.indices?.elim t.role TokenRole.indexed
  return {t.atCell origin.toSite with role}

/-- A qualifier may be grouped with any of its fields. -/
private def catalogSuffix (env : Substitution.Bindings) (ts : Array Token) (i groups : Nat) (value : String) : Bool :=
  if h : i < ts.size then
    match ts[i].text with
    | "::" => true
    | "." =>
      let projection := (value.front == '(' || value.contains ':') && ts[i+1]?.any fun t =>
        let member := if privateName t.text || t.text.contains '{' then token env t else t
        member.unquoted.text matches "mask" | "bits"
      (!projection && !Core.ByteLiterals.quoted value && !value.contains '[') ||
        catalogSuffix env ts (i+2) groups value
    | ")" => groups > 0 && catalogSuffix env ts (i+1) (groups-1) value
    | _ => false
  else false
termination_by ts.size-i

/-- A value projection can select a literal, a code member or an indexed place. -/
def catalogOperand (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (value : String) :=
  let groups := Logical.Calls.through i (fun n => ts[i-1-n]!.text == "(") 0
  let first := i-groups
  let query := first > 0 && (ts[first-1]!.text == "as" ||
    (groups > 0 && (ts[first-1]!.operandName.text matches "nameof" | "maskof")))
  query || catalogSuffix env ts (i+1) groups value

private def boundary (word : String) := word matches ":" | ".." | ":=" | "=" | "=>" | ";"

/-- Search outward from the argument for a type application, a local
    declaration or a worker header. Skip balanced groups in earlier
    dimensions, but stop inside value arguments. -/
def inType (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (follows := false) : Bool := Id.run do
  unless i ≥ 2 do return false
  let prev := ts[i-1]!.text
  let argument := prev matches "[" | "<" | "," | "&"
  unless argument || prev == ":" || prev == ".." do return false
  let mut groups := 0
  for n in [:i] do
    let j := i-1-n
    let t := ts[j]!
    if t.text == ")" then groups := groups+1
    if t.text == "(" then
      if groups == 0 then return false
      groups := groups-1
    if boundary t.text then
      -- An assignment supplies a value. An earlier worker cannot type it.
      if t.text == "=" then return false
      if t.text == ":" && j > 0 && localInBody env ts (j-1) then return true
      break
    if argument && j > 0 && (Parser.applicationEnd ts j ts[j-1]! t).any (i < ·) then return true
  let rhs := i - Logical.Calls.through i (fun j =>
    !(ts[i-1-j]!.text matches ":=" | "=>" | ";" | "<indent>" | "<dedent>")) 0
  unless rhs > 0 && ts[rhs-1]!.text == ":=" do return false
  let some head := workerHead? ts (rhs-1) env | return false
  let (_,stop,nested) := workerExtent ts (rhs-1) head
  return i < stop && Logical.Layout.Line.headerBody (ts.extract head stop) 1 (follows || nested)

/-- Application lookahead treats explicit counts as numbers. Preserve
    offsets so the selected counts still refer to the original tokens. -/
def typeShape (ts : Array Token) (counts : Array Dimension.Count) : Array Token := Id.run do
  let mut out := ts
  for c in counts do
    if c.owner != c.first then
      for j in [c.first:c.stop] do out := out.set! j (ts[j]!.toSite.token "1")
  return out

/-- Keep multiline counts in an inline body until layout has seen their parentheses. -/
def typedCounts (ts : Array Token) (indented : Bool) (header := 0) :=
  let counts := Dimension.uses ts
  if header == ts.size then counts else
  let shape := typeShape ts counts
  counts.filter fun c => c.owner < header ||
    (header == 0 || ts[c.first]!.line == ts[c.stop]!.line) && inType {} shape c.owner indented

/-- The row may supply both the loop keyword and the separator. -/
private def selectorStart (env : Substitution.Bindings) (ts : Array Token) (j : Nat) :=
  j > 0 && (token env ts[j-1]!).text == "in" && staticHeader ts (token env) (j-1)

/-- Table cells can become declarations or places in an inner selection. -/
private def tableCell (env : Substitution.Bindings) (ts : Array Token) (groups : Nat) : Nat → Bool
  | 0 => false
  | j+1 => match ts[j]!.text with
    | "]" => tableCell env ts (groups+1) j
    | "[" =>
      if groups > 0 then tableCell env ts (groups-1) j
      else selectorStart env ts j
    | "=" | ":=" | "=>" | ";" => false
    | _ => tableCell env ts groups j

/-- Inside an explicit count, a substituted operand supplies its selected value. -/
def lexicalOperand (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (value : String) : Bool := Id.run do
  if catalogOperand env ts i value || (selectorStart env ts i && (Family.Range.dots? ts i).isNone) ||
      tableCell env ts 0 i then return true
  let next := ts[i+1]?
  if next.any (·.text == "(") then return true
  let target := next.any (Parser.applicationStart ts[i]!)
  if target && (Parser.angleEnd ts (i+2) 1).isSome then return true
  let prev := if i < 2 then "" else ts[i-1]!.text
  unless target || (prev matches "<" | "," | "&") do return prev != "[" && inType env ts i
  let typed := inType env ts i
  if typed && prev == "<" then return true
  let stop := Logical.Rows.stop ts i ts.size
  let terminal := fun t =>
    let word := (token env t).text
    if target then word matches "(" | "." else word matches ">" | ">>"
  if !typed && !ts.any terminal (i+1) stop then return false
  let first := i - Logical.Calls.through i (fun j => !boundary ts[i-1-j]!.text) 0
  let row := ts.extract first stop
  let ty := (row.map (token env)).set! (i-first) ts[i]!
  let counts := Dimension.uses ty
  if counts.any (fun c => c.first ≤ i-first && i-first < c.stop) then return false
  if typed then return true
  -- A joined name or computed count can hide a balanced application.
  let shape := (typeShape ty counts).map fun t =>
    if t.text.contains '{' then {t with text := "T"} else t
  let j := i-first
  return (target && (Parser.applicationEnd shape (j+1) ts[i]! shape[j+1]!).isSome) ||
    (prev != "[" && inType env shape j)

/-- A forwarded cell can already carry the place of an earlier row. -/
def placeSite (t : Token) := match t.role with
  | .catalog _ cell _ => cell
  | _ => t.toSite

/-- An expression reads the cell's place with its original index sites. -/
@[inline] def resolveCell (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token) : Token := Id.run do
  let .catalog place cell indices := t.role | return t
  if Family.followsQuote t.text || lexicalOperand env ts i place then return t
  let role := if indices.isEmpty then .ordinary else TokenRole.indexed indices
  return {t.atCell cell with text := place, role}

/-- Backticks let a declaration reader keep the literal and a place
    reader take the selected cell. -/
@[inline] def selected (sources : Array RowOrigin) (sites : RowSites) (env : Substitution.Bindings) (ts : Array Token)
    (i : Nat) (source value : Token) : Token := Id.run do
  if let .spelling key := value.role then
    if source.text != value.text then
      let chosen := locate sites env source {value with role := .ordinary}
      if protectedLiteral sources source key && lexicalOperand env ts i value.text then
        let indices := match chosen.role with
          | .indexed ks | .catalog _ _ ks => ks
          | _ => []
        return {source with text := key, role := .catalog chosen.receiverKey.text (placeSite chosen) indices}
      return chosen
  return locate sites env source value

/-- An ordinary token with no binding cannot acquire a cell site.
    Ranges and interpolated names can still refer to other keys. -/
@[inline] def unbound (env : Substitution.Bindings) (t : Token) :=
  (t.role matches .ordinary) && !roleMarker t.text && !t.text.contains '{' && !env.contains t.text

/-- Bind in source order without saving an environment for each token. -/
def walk (ts : Array Token) (outer : Substitution.Bindings) (i : Nat)
    (stack : List Scope) (out : Array Token) (sites : RowSites := none) (sources : Array RowOrigin := #[]) : Array Token :=
  if h : i < ts.size then
    let t := ts[i]
    let next := step ts outer stack i t sources
    let emitted := if unbound next.1 t || literal sources next.1 ts i t then t
      else resolveCell next.1 ts i (selected sources sites next.1 ts i t (token next.1 t))
    walk ts outer (i+1) next.2 (out.push emitted) sites sources
  else out
termination_by ts.size-i

end RowBinding

def bindRow (f : Family) (row : Array String × Nat) (template : Array Token) (sources : Array RowOrigin := #[]) :=
  let env := Substitution.environment f.names row.1
  RowBinding.walk template env 0 [] (Array.mkEmpty template.size) (f.origins row.2 env) sources

end Vive.Surface.Frame
