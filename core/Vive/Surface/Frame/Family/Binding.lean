-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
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

private def operandClose? (ts : Array Token) (i : Nat) : Option String := do
  let opening := ts[i-1]!
  if opening.text == "[" then
    guard (i == 1 || ts[i-2]!.line != opening.line ||
      ["=",":=","=>","return","fail","then","else","(","[",",",":"].contains ts[i-2]!.text || Column.selected ts (i-1))
    return "]"
  guard (opening.text == "(" && i ≥ 2)
  let head := ts[i-2]!.text
  guard (head == "." || Template.adjacent ts (i-2) && (Identifier.valid head || privateName head || head == ">"))
  return ")"

/-- A finite initializer, positional constructor or call can select
    its entire operand list. A subscript is still an ordinary expression. -/
def elementClose? (ts : Array Token) (i : Nat) : Option String := do
  guard (i > 0 && ts[i]!.text == "static" && ts[i+1]?.any (·.text == "for"))
  operandClose? ts i

def LocalMark.token (m : LocalMark) (t : Token) :=
  {t with text := privateSymbol t.text, role := m.spelling?.elim t.role .spelling}

namespace RowBinding

structure Scope where
  column : Nat
  binder : Nat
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

/-- A complete binder owns its scope. A fragment can put another
    pair of braces around a supplied hole. Unless bound separately,
    both spellings select the explicit, bare or protected column. -/
@[inline] def cellKey (env : Substitution.Bindings) (key : String) :=
  if key.front == '{' && !env.contains key then
    let name := (key.dropWhile (· == '{')).takeWhile (· != '}')
    let hole := "{" ++ name ++ "}"
    if env.contains hole then hole else if env.contains name then name else "`" ++ name ++ "`"
  else key

private def overlaps (env : Substitution.Bindings) (key : String) :=
  env.contains (cellKey env key)

private def shadow (env : Substitution.Bindings) (name : String) :=
  if name.startsWith "{" then env.insert name name else env.erase name

def interpolated (sources : Array RowOrigin) (t : Token) :=
  sources[t.sourceLine-1]?.any fun row =>
    Replacement.lookup row.changes (t.sourceColumn-1) false fun first width offset =>
      row.fragment.any fun origin =>
        let start := origin.source.toSubstring.drop first
        let hole := (start.take width).toString
        start.front == '{' && (origin.holeInput? row.caller hole).isSome ||
          (origin.copiedHole? hole offset).any (·.spelling?.isSome)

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

/-- The header that binds a name can differ from the file supplying
    its selected cell. Ordinals have a header and no cell site. -/
structure Lexical where
  rows : Array RowOrigin := #[]
  headers : RowHeaders := []

/-- A helper's literal stays in its definition. Inputs supplied to
    the enclosing directive can still pass through that helper. -/
def visible (rows : Array RowOrigin) (headers : RowHeaders) (id : String × Nat)
    (key : String) : Bool := Id.run do
  let some (_,line) := headers.find? (·.1.contains key) | return true
  let some binder := rows[line-1]? | return true
  if binder.statement? == some id then return true
  return binder.fragment.any fun f => f.keys.fold (init:=false) fun kept _ input =>
    kept || input.modules.any fun (_,m) => m.inputs?.any (·.definition == id)

def Lexical.free (lex : Lexical) (t : Token) (key : String) :=
  ((ownerAt? lex.rows t.toSite).bind (·.inputs?)).any fun provider =>
    !visible lex.rows lex.headers provider.definition key

/-- A component can arrive through a helper's default, a written
    argument or a forwarded path. Use its own supplying column. -/
def Lexical.excludes (lex : Lexical) (t : Token) (i : Nat) (name key : String) : Bool :=
  if lex.headers.isEmpty || privateName name || name.contains '{' then false
  else
    let part := if i == 0 then t else
      -- Each rendered private symbol has one extra terminal character.
      let off := if t.text.contains Identifier.privatePrefix.front then
          i - ((t.text.take i).splitOn Identifier.privatePrefix).length.pred
        else i
      match t.part with
      | .argument parent role start => {t with part := .argument parent role (start+off)}
      | _ => {t with sourceColumn := t.sourceColumn+off}
    lex.free part key

def Lexical.binding? (lex : Lexical) (env : Substitution.Bindings) (t : Token)
    (i : Nat) (name key : String) :=
  (env[key]?).filter fun _ => !lex.excludes t i name key

/-- Render the holes in source order. Unbound private names keep their
    new positions for the next static row. Inserted text is never rescanned. -/
@[specialize] def compose (t : Token) (holes : LocalMarks)
    (plain : String → String) (slot : Nat → LocalMark → String → String × Bool) : Token := Id.run do
  let mut pos := 0
  let mut text := ""
  let mut pending := []
  for (start,mark) in holes do
    let src := t.text.toSubstring.drop pos
    text := text ++ plain (src.take (start-pos)).toString
    let (value,keep) := slot start mark (((src.drop (start-pos)).take mark.width).toString)
    if keep then pending := (text.length,{mark with width := value.length}) :: pending
    text := text ++ value
    pos := start+mark.width
  let role := if pending.isEmpty then .ordinary else .composed pending.reverse
  return {t with role,text := text ++ plain (t.text.drop pos)}

/-- An exact wrapped input supplies the key itself. An interpolation
    of a plain input can select a separate brace binding. -/
def markedKey (mark : LocalMark) (name : String) :=
  if mark.spelling?.isNone && !privateName name then name else "{" ++ name ++ "}"

def composed (env : Substitution.Bindings) (t : Token) (holes : LocalMarks) (lex : Lexical := {}) :=
  compose t holes (fun part => if part.contains '{' then bindName env part else part)
    fun i mark key =>
      let binder := cellKey env (markedKey mark key)
      match lex.binding? env t i key binder with
      | none => (key,true)
      | some value =>
        if binder.front == '{' && binder == value then (key,true)
        else (Substitution.spelling (key != t.text) value,false)

def explicitKey? (env : Substitution.Bindings) (t : Token) := (Family.wholeHole? t).filter env.contains

def firstKey (env : Substitution.Bindings) (t : Token) (lex : Lexical := {}) :=
  match t.role with
  | .composed ((0,m) :: _) => match explicitKey? env t with
    | some key => key
    | none => if (lex.binding? env t 0 t.text t.text).isSome then t.text else markedKey m (t.text.take m.width)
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

@[inline] def token (env : Substitution.Bindings) (t : Token) (lex : Lexical := {}) :=
  match t.role with
  | .composed parts =>
    -- An inner directive can bind the complete name built by an outer row.
    let key := (explicitKey? env t).getD t.text
    match lex.binding? env t 0 t.text key with
    | some text => if key != t.text && key == text then t else {t with text,role := .ordinary}
    | none => composed env t parts lex
  | _ => (bound? env t).getD t

/-- The selector reads the outer row. Only binders that overlap with
    that row need a scope during this substitution. -/
private def nestedScope (ts : Array Token) (i : Nat) (outer : Substitution.Bindings) : Option Scope := do
  let keyword ← ts[i+1]?
  if FamilyDirective.operation ts i == "let" then
    let (key,s) ← (StaticWord.binder "" ts i).toOption
    guard (overlaps outer key)
    return ⟨ts[i]!.column-1,i+1,s.pos,StaticWord.lineEnd ts ts[i]!.line s.pos,outer,shadow outer key,none,0,none⟩
  let op := if keyword.text == "for" || keyword.text == "expand" then keyword.text else (token outer keyword).text
  guard (op == "for" || op == "expand")
  let (head,s) ← (Pass.finish (Family.binders true <* expect "in") {path := "", tokens := ts, pos := i+2}).toOption
  let names := head.names.filter (overlaps outer)
  guard (!names.isEmpty)
  let inner := names.foldl shadow outer
  let close := if i > 0 && op == "for" then operandClose? ts i else none
  let stop := close.bind fun c => elementEnd? ts s.pos [c]
  return ⟨ts[i]!.column,i+2,s.pos,selectorEnd ts s.pos,outer,inner,stop,0,none⟩

private def workerHead? (ts : Array Token) (i : Nat) (env : Substitution.Bindings) : Option Nat := do
  let word := (token env (← ts[i+1]?)).text
  if word == "fn" then return i+1
  guard (word == "move" && ts[i+2]?.any (fun t => (token env t).text == "fn"))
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
  return ⟨column,head,head,head+1,outer,inner,none,0,some (annotations.map (· + head))⟩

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
    Replacement.lookup row.changes (t.sourceColumn-1) false fun first width offset =>
      offset == 0 || row.fragment.any fun origin =>
        (origin.copiedHole? ((origin.source.drop first).take width) offset).isSome

@[inline] def Lexical.literal (lex : Lexical) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token) :=
  RowBinding.literal lex.rows env ts i t || !lex.headers.isEmpty && match t.role with
  | .ordinary => !t.text.contains '{' && lex.free t t.text
  | .composed [(0,m)] => m.width == t.text.length && !t.text.contains '{' &&
      !privateName t.text && lex.free t (cellKey env (firstKey env t))
  | _ => false

/-- The first part of a name supplies its scope. In `{provider}_read`
    that is the selected cell, in `read_{kind}` it is the template. -/
def locate (sites : RowSites) (env : Substitution.Bindings) (source t : Token)
    (lex : Lexical := {}) : Token := Id.run do
  if sites.isNone && source.text != ".." then return t
  let key := firstKey env source lex
  if roleMarker key && key == t.text then
    let cells := env.toList.map fun (name,value) => (name,value,sites.get? name)
    return {t with role := t.role.recordRange (.select cells lex.headers)}
  let leading := key.front == '{' || (source.role matches .composed ((0,_)::_))
  let key := cellKey env key
  let some name := env[key]? | return t
  if !leading && name != t.text then return t
  if (source.role matches .composed _) && lex.excludes source 0 source.text key then return t
  let some origin := sites.get? key | return t
  let role := if leading && name != t.text then t.role else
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
@[inline] def selected (lex : Lexical) (sites : RowSites) (env : Substitution.Bindings) (ts : Array Token)
    (i : Nat) (source value : Token) : Token := Id.run do
  if let .spelling key := value.role then
    if source.text != value.text then
      let chosen := locate sites env source {value with role := .ordinary}
      if protectedLiteral lex.rows source key && lexicalOperand env ts i value.text then
        let indices := match chosen.role with
          | .indexed ks | .catalog _ _ ks => ks
          | _ => []
        return {source with text := key, role := .catalog chosen.receiverKey.text (placeSite chosen) indices}
      return chosen
  return locate sites env source value lex

/-- An ordinary token with no binding cannot acquire a cell site.
    Ranges and interpolated names can still refer to other keys. -/
@[inline] def unbound (env : Substitution.Bindings) (t : Token) :=
  (t.role matches .ordinary) && !roleMarker t.text && !t.text.contains '{' && !env.contains t.text

/-- A selector reads the enclosing names. The body reads the shadowed
    bindings until the first dedent or closing delimiter. -/
@[inline] def bindings (ts : Array Token) (outer : Substitution.Bindings)
    (live : List Scope) (i : Nat) (t : Token) (sources : Array RowOrigin) : Substitution.Bindings :=
  match live with
  | [] => outer
  | s::_ =>
    if i >= s.body then
      if s.workerTypes?.any (fun (types : List Nat) => types.contains i || interpolated sources t) then s.outer else s.inner
    else if i < s.binder || i >= s.selector then s.outer
    else if ts[i-1]!.text == "{" then {} else s.inner

@[inline] def descend (ts : Array Token) (env : Substitution.Bindings)
    (live : List Scope) (i : Nat) (head : String) (sources : Array RowOrigin) : List Scope :=
  if head == "static" && !env.isEmpty then
    (nestedScope ts i env).elim live (· :: live)
  else if head == ":=" && !env.isEmpty then
    (workerScope sources ts i env).elim live (· :: live)
  else live

abbrev InnerRows := Array (Option Substitution.Bindings)

/-- Only a nested selection in a shadowed scope needs an override. -/
@[inline] def remember (scopes : InnerRows) (size i : Nat) (t : Token)
    (stack : List Scope) (env : Substitution.Bindings) :=
  if !stack.isEmpty && t.text == "static" then
    (if scopes.isEmpty then Array.replicate size none else scopes).set! i (some env)
  else scopes

/-- Bind in source order and retain the scope of each nested selection. -/
def walk (ts : Array Token) (outer : Substitution.Bindings) (i : Nat)
    (stack : List Scope) (out : Array Token) (sites : RowSites := none) (lex : Lexical := {})
    (scopes : InnerRows := #[]) : Array Token × InnerRows :=
  if h : i < ts.size then
    let t := ts[i]
    let live := if stack.isEmpty then [] else active ts i t stack
    let sources := lex.rows
    let env := bindings ts outer live i t sources
    let plain := unbound env t || lex.literal env ts i t
    let value := if plain then t else token env t lex
    let next := descend ts env live i value.text sources
    let emitted := if plain then t else resolveCell env ts i (selected lex sites env ts i t value)
    walk ts outer (i+1) next (out.push emitted) sites lex (remember scopes ts.size i emitted stack env)
  else (out,scopes)
termination_by ts.size-i

/-- A nested selector reads the current row. Its body still has the
    authored operands, including any formal bound by a later worker. -/
structure Context where
  template : Array Token
  env : Substitution.Bindings
  sites : RowSites
  scopes : InnerRows
  fallback : List String
  lexical : Lexical

/-- A worker leaves a braced fallback for each hidden bare column.
    A nearer bare binder takes precedence over that fallback only. -/
def Context.inside (c : Context) (i : Nat) :=
  let selected := c.scopes[i]?.join
  let fallback := selected.elim c.fallback fun hidden =>
    hidden.fold (init:=c.fallback) fun names key _ =>
      if key.front == '{' && !c.env.contains key then key :: names else names
  {c with env := selected.getD c.env, fallback}

/-- A compound name can select a generated column. A single hole
    selects the cell itself, even if it spells a later binder. -/
private def assembled (t : Token) : Bool :=
  match t.role with
  | .composed [(0,m)] => m.width < t.text.length
  | .composed _ => true
  | _ => t.text.contains '{' && !Family.bracedName t.text

/-- A worker keeps its own bare input name in the selector. Match an
    explicit hole only against that invocation's address. -/
@[inline] def Context.innerHole? (p : Context) (first : Nat) (names : Array String)
    (origins : Array RowOrigin) (t : Token) : Option String := do
  let .composed [(0,m)] := t.role | none
  let key ← m.spelling?
  guard (names.contains key && m.width == t.text.length)
  let header ← origins[p.template[first-1]!.sourceLine-1]?
  let slot ← header.caller[key]?
  guard ((slot == t.text || slot.startsWith privateStem && privateSymbol slot == t.text) && (explicitKey? p.env t).isNone)
  return "{" ++ key ++ "}"

/-- Keep an explicitly selected outer value when a worker shadows its
    column, and any completed name bound here. Read the other operands
    with all active columns visible. -/
def Context.body (p : Context) (first : Nat) (written : Array Token) (names : Array String) (origins : Array RowOrigin) :=
  let read := fun i (supplied : Token) =>
    let source := p.template[first+i]!
    if let some key := p.innerHole? first names origins source then
      {source with text := key, role := .ordinary}
    else if supplied.text != source.text &&
        ((interpolated origins source && !p.env.contains (firstKey p.env source)) ||
         (names.contains supplied.text && assembled source)) then supplied else source
  written.foldl (init := Array.mkEmpty written.size) fun out t => out.push (read out.size t)

def columns (parent : Option Context) (f : Family) (row : Array String × Nat) : Substitution.Bindings × RowSites :=
  match parent with
  | none =>
    let env := Substitution.environment f.names row.1
    (env,f.origins row.2 env)
  | some p =>
    let here := f.origins row.2
    let sites := if p.sites.isNone then here else some fun key =>
      if f.names.contains key then here.get? key else p.sites.get? key
    let env := p.fallback.foldl (fun env key =>
      if f.names.contains (Family.unbraced key) then env.erase key else env) p.env
    (Substitution.addColumns env f.names row.1,sites)

@[inline] def apply (parent : Option Context) (f : Family) (row : Array String × Nat)
    (template : Array Token) (lex : Lexical) : Array Token × Context :=
  let (env,sites) := columns parent f row
  let (bound,scopes) := walk template env 0 [] (Array.mkEmpty template.size) sites lex
  let fallback := parent.elim [] fun p => p.fallback.filter fun key => env.contains key && !f.names.contains key
  (bound,⟨template,env,sites,scopes,fallback,lex⟩)

def lexical (parent : Option Context) (origins : Array RowOrigin) (names : Array String) (line : Nat) : Lexical :=
  if origins.isEmpty then {} else ⟨origins,(names,line) :: parent.elim [] (·.lexical.headers)⟩

/-- Select each row in source order. Statement and operand readers
    share the authored template, indentation and enclosing columns. -/
@[inline] abbrev foldM (outer : Option Context) (i line first : Nat) (source : Array Token) (removed : Nat)
    (f : Family) (origins : Array RowOrigin) (out : Array Token)
    (visit : Array Token → Nat → Array Token → Context → Except String (Array Token)) :=
  let parent := outer.map (·.inside i)
  let raw := parent.elim source fun p => p.body first source f.names origins
  let template := dedent (rowTemplate raw) removed
  let lex := lexical parent origins f.names line
  Analysis.Indexed.foldlArrayM f.rows out fun acc index row =>
    let (bound,context) := apply parent f (row,index) template lex
    visit acc index bound context

end RowBinding
end Vive.Surface.Frame
