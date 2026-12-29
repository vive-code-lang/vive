-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.DeferredIndex
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Family.StaticWord
import Vive.Surface.Frame.Logical.Traversal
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
  worker? : Option (Std.HashSet Nat) := none

private def selectorEnd (ts : Array Token) (start : Nat) :=
  match ts[start]?.map (·.text) with
  | some "[" => Template.bracketEnd ts start 0
  | _ => (Family.Range.dots? ts start).elim (start+1) fun dots => Family.Range.next ts (dots+1)

/-- The first component of an interpolation selects its lexical slot. -/
@[inline] def cellKey (key : String) :=
  if key.front == '{' then
    Family.bindingName ((key.drop 1).takeWhile (· != '}'))
  else key

def interpolated (sources : Array RowOrigin) (t : Token) :=
  sources[t.sourceLine-1]?.any fun row =>
    row.lookup (t.sourceColumn-1) false fun first width offset =>
      row.fragment.any fun origin =>
        let start := origin.positions.suffix first
        let hole := (start.take width).toString
        offset == 0 && start.front == '{' && (row.argument? hole).any (·.length ≤ t.text.length) ||
          (origin.copiedHole? hole offset).any (·.spelling?.isSome)

/-- A supplied name keeps its issuer inside a worker or call label. -/
private def suppliedName (sources : Array RowOrigin) (t : Token) :=
  interpolated sources t || sources[t.sourceLine-1]?.any fun row =>
    if let .bound _ (some arg) offset := row.token t.sourceColumn then
      (arg.holes.lookup offset).isSome
    else false

/-- A static value can cross many later workers. Read the full
    signature only if the row can shadow one of its names. -/
private def overlapsWorker (ts : Array Token) (head : Nat) (env : Substitution.Bindings) : Bool := Id.run do
  let line := ts[head]!.line
  let mut depth := 0
  for j in [head+1:ts.size] do
    let t := ts[j]!
    if t.line != line then return depth != 0 || Logical.Rows.continued ts j
    if t.text == ".." || j == head+1 && t.text == ":" then return true
    let mark := Logical.Rows.singleByte t.text
    if mark == Lexer.ascii '(' || mark == Lexer.ascii ')' || mark == Lexer.ascii ':' || mark == Lexer.ascii ',' then
      depth := Logical.Rows.depthAfter t.text depth
    else
      if t.text == "=>" then return false
      if env.contains (Family.operandKey t.placeKey.text) then return true
      if ts[j-1]!.text != ":" && Logical.implicitRole ts j then return true
  return false

/-- The header that binds a name can differ from the file supplying
    its selected cell. Ordinals have a header and no cell site. -/
structure Lexical where
  rows : Array RowOrigin := #[]
  headers : RowHeaders := []
  workerRoles : Array Token → List (String × String) := fun _ => []
  cells : RowSites := none

/-- A helper's literal stays in its definition. Inputs supplied to
    the enclosing directive can still pass through that helper. -/
def visible (rows : Array RowOrigin) (headers : RowHeaders) (id : String × Nat)
    (key : String) : Bool := Id.run do
  let some (_,line) := headers.find? (·.1.contains key) | return true
  let some binder := rows[line-1]? | return true
  if binder.statement? == some id then return true
  return binder.fragment.any fun f => f.keys.fold (init:=false) fun kept _ input =>
    kept || input.modules.any fun (_,m) => m.inputs?.any (·.definition == id)

/-- A forwarded role is read at the range. Its parameter and offset
    identify the same operand as a written use. -/
@[inline] def operand (row : RowOrigin) (t : Token) : TokenOrigin :=
  match t.part with
  | .argument _ key offset => .bound key (row.fragment.bind (·.keys[key]?)) offset
  | _ => row.token t.sourceColumn

/-- A body binder may have the spelling of an earlier argument. It
    cannot supply that argument's occurrence in a later default. -/
def Lexical.precedes (lex : Lexical) (t : Token) (site? : Option (String × Nat)) :=
  site?.any fun site => lex.rows[t.sourceLine-1]?.any fun row =>
    ((operand row t).uses row).any fun arg => (arg.2 matches .selected) && arg.1 == site

def Lexical.before (lex : Lexical) (t : Token) (key : String) :=
  (lex.headers.find? (·.1.contains key)).any fun (_,line) =>
    lex.precedes t (lex.rows[line-1]?.bind (·.statement?))

def Lexical.foreign (lex : Lexical) (t : Token) (key : String) :=
  ((ownerAt? lex.rows t.toSite).bind (·.inputs?)).any fun provider =>
    !visible lex.rows lex.headers provider.definition key

def Lexical.free (lex : Lexical) (t : Token) (key : String) :=
  lex.before t key || lex.foreign t key

/-- A hole in a parameter can request the surrounding column.
    A body hole requires an input supplied from that column's scope. -/
def Lexical.suppliedColumn (lex : Lexical) (provider : StatementInputs) (key : String) :=
  let target := Family.roleKey key
  provider.parameter || provider.caller.fold (init:=false) fun found name value =>
    found || Family.roleKey value == target && (provider.find? name).any fun arg =>
      arg.supplier?.all (fun id => visible lex.rows lex.headers id key)

def Lexical.unsupplied (lex : Lexical) (t : Token) (key : String) :=
  ((ownerAt? lex.rows t.toSite).bind (·.inputs?)).any fun provider =>
    !visible lex.rows lex.headers provider.definition key &&
      (!lex.suppliedColumn provider key ||
        !provider.parameter && !t.text.contains '{' && !provider.caller.contains key &&
          !((lex.headers.find? (·.1.contains t.text)).bind fun (_,line) =>
            lex.rows[line-1]?.bind (·.statement?)).any (· == provider.definition))

/-- Each rendered private symbol has one extra terminal character. -/
private def component (t : Token) (i : Nat) : Token :=
  let off := if t.text.contains Identifier.privatePrefix.front then
      i - ((t.text.take i).splitOn Identifier.privatePrefix).length.pred
    else i
  match t.part with
  | .argument parent role start => {t with part := .argument parent role (start+off)}
  | _ => {t with sourceColumn := t.sourceColumn+off}

/-- A component can arrive through a helper's default, a written
    argument or a forwarded path. Use its own supplying column. -/
def Lexical.excludes (lex : Lexical) (t : Token) (i : Nat) (name key : String) : Bool :=
  !lex.headers.isEmpty && !privateName name && !name.contains '{' &&
    lex.free (if i == 0 then t else component t i) key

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
    -- A forwarded name can carry marks from the default that
    -- assembled it. Its complete hole consumes those pieces.
    if start < pos then continue
    let src := t.text.toSubstring.drop pos
    text := text ++ plain (src.take (start-pos)).toString
    let (value,keep) := slot start mark (((src.drop (start-pos)).take mark.width).toString)
    if keep then pending := (text.length,{mark with width := value.length}) :: pending
    text := text ++ value
    pos := start+mark.width
  let role := if pending.isEmpty then .ordinary else .composed pending.reverse
  return {t with role,text := text ++ plain (t.text.drop pos)}

/-- A marked private local uses the slot of its issuing invocation. -/
def markedKey (mark : LocalMark) (name : String) :=
  (mark.spelling?.filter privateName).getD (Family.operandKey name)

/-- A private declaration can begin with the name of a column.
    Its literal root stays private when that column supplies the suffix. -/
private def Lexical.generatedRoot (lex : Lexical) (t : Token) (m : LocalMark) :=
  m.width < t.text.length && lex.rows[t.sourceLine-1]?.any fun row =>
    if let .bound name (some entry) 0 := operand row t then
      entry.generatedPrefix && !Family.inBraces name
    else false

private def bindComponent (env : Substitution.Bindings) (t : Token) (lex : Lexical)
    (i : Nat) (mark : LocalMark) (key : String) :=
  if i == 0 && lex.generatedRoot t mark then (key,true) else
  let binder := cellKey (markedKey mark key)
  match lex.binding? env t i key binder with
  | none =>
    -- Keep the written offsets for suffixes of a newly private root.
    let root := if i == 0 && mark.width < t.text.length then mark.spelling?.filter privateName else none
    (root.getD key,true)
  | some value => (Substitution.spelling (key != t.text) value,false)

def composed (env : Substitution.Bindings) (t : Token) (holes : LocalMarks) (lex : Lexical := {}) :=
  compose t holes (fun part => if part.contains '{' then bindName env part else part)
    (bindComponent env t lex)

def explicitKey? (env : Substitution.Bindings) (t : Token) :=
  match t.role with
  | .composed [(0,m)] =>
    if m.width == t.text.length then m.spelling?.filter (fun k => privateName k && env.contains k)
    else none
  | _ => none

/-- A nearer column inside a worker can shadow its formal. -/
@[specialize] def workerColumn? (headers : RowHeaders) (has : String → Bool)
    (name slot : String) (w : WorkerRead) : Option String :=
  headers.findSome? fun (keys,line) => do
    guard (w.line ≤ line)
    let visible := fun key => keys.contains key && has key
    if visible slot then return slot
    if let some alias := w.alias?.filter visible then return alias
    if visible name then return name
    none

def firstKey (env : Substitution.Bindings) (t : Token) (lex : Lexical := {}) :=
  match t.role with
  | .composed ((0,m) :: _) => match explicitKey? env t with
    | some key => key
    | none =>
      if (lex.binding? env t 0 t.text t.text).isSome || lex.generatedRoot t m then t.text
      else markedKey m (t.text.take m.width)
  | .privateWord key formal => (formal.bind (workerColumn? lex.headers env.contains t.text key)).getD key
  | .ordinary | .spelling _ => Family.operandKey t.text
  | _ => t.text

/-- An unselected private place keeps its keyword spelling. -/
@[inline] def bound? (env : Substitution.Bindings) (t : Token) (lex : Lexical := {}) : Option Token :=
  match t.role with
  | .privateWord .. => env[firstKey env t lex]?.map fun text => {t with text,role := .ordinary,lexical := false}
  | _ =>
    let text := bindName env t.text
    if text == t.text && !env.contains (Family.operandKey t.text) then none
    else some {t with text,lexical := false}

@[inline] def token (env : Substitution.Bindings) (t : Token) (lex : Lexical := {}) :=
  match t.role with
  | .composed parts =>
    -- An inner directive can bind the complete name built by an outer row.
    let key := (explicitKey? env t).getD t.text
    match lex.binding? env t 0 t.text key with
    | some text =>
      if key != t.text && key == text then {t with lexical := false}
      else {t with text,role := .ordinary,lexical := false}
    | none => composed env t parts lex
  | _ => (bound? env t lex).getD t

/-- The selector reads the outer row. A literal separator or binder
    that overlaps with that row keeps its own spelling. -/
private def nestedScope (ts : Array Token) (i : Nat) (outer : Substitution.Bindings) : Option Scope := do
  let keyword ← ts[i+1]?
  if FamilyDirective.operation ts i == "let" then
    let (key,s) ← (StaticWord.binder "" ts i).toOption
    guard (outer.contains key)
    return ⟨ts[i]!.column-1,i+1,s.pos,StaticWord.lineEnd ts ts[i]!.line s.pos,outer,outer.erase key,none,0,none⟩
  let op := keyword.text
  guard (op == "for" || op == "expand")
  let (head,cursor) ← (Pass.finish (Family.binders true <* expect "in")
    {path := "",tokens := ts,pos := i+2}).toOption
  let start := cursor.pos
  let names := head.names.filter outer.contains
  guard (!names.isEmpty)
  let inner := names.foldl (·.erase ·) outer
  let close := if i > 0 && op == "for" then operandClose? ts i else none
  let stop := close.bind fun c => elementEnd? ts start [c]
  return ⟨ts[i]!.column,i+2,start,selectorEnd ts start,outer,inner,stop,0,none⟩

private def workerHead? (ts : Array Token) (i : Nat) : Option Nat := do
  let word := (← ts[i+1]?).text
  if word == "fn" then return i+1
  guard (word == "move" && ts[i+2]?.any (·.text == "fn"))
  return i+2

@[inline] private def workerExtent (ts : Array Token) (i head : Nat) :=
  let start := i - Logical.Calls.through i (fun j => ts[i-1-j]!.line == ts[i]!.line) 0
  let column := ts[start]!.column
  let stop := Logical.Rows.stop ts head ts.size
  (start,column,stop,ts[stop]?.any (·.column > column))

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

/-- Static bodies may contain several logical rows without sentinels. -/
def destinationSites (ts : Array Token) : Thunk (Std.HashSet Nat) := Thunk.mk fun _ => Id.run do
  let mut names := {}
  let mut stop := 0
  for first in [:ts.size] do
    if first < stop then continue
    stop := Logical.Rows.stop ts first ts.size
    let row := (ts.extract first stop).push (ts[first]!.toSite.token "<eof>")
    for i in localLabels row do names := names.insert (first+i)
  return names

private def staticHeader (ts : Array Token) : Nat → Bool
  | 0 => false
  | j+1 =>
    let head := ts[j]!
    Logical.Calls.loopHead head ts[j+1]? || head.text != "in" && staticHeader ts j

/-- A literal belongs to its supplying fragment, even through a relay. -/
def protectedLiteral (sources : Array RowOrigin) (t : Token) (key : String) :=
  key.front == '`' && !sources[t.sourceLine-1]?.any fun row =>
    match (row.owner? t.sourceColumn).bind (·.inputs?) with
    | some owner => (owner.find? key).isSome
    | none => row.fragment.any (·.keys.contains key)

/-- A label precedes a single colon. In `fn:Sig:T`, Sig names a signature. -/
def memberSite (sources : Array RowOrigin) (env : Substitution.Bindings) (ts : Array Token) (i : Nat)
    (labels := destinationSites ts) :=
  let after := i > 0 && match ts[i-1]!.text with
    | "." | "::" => true
    | "in" =>
      let name := ts[i]!.operandName.text
      protectedLiteral sources ts[i]! name && !env.contains (Family.operandKey name) &&
      (Family.Range.dots? ts i).isNone && staticHeader ts (i-1)
    | _ => false
  after || !(i > 0 && (Substitution.procedureHead ts[i-1]!.text || ts[i-1]!.text == ":")) &&
    (ts[i+1]?.any (·.text == ":") && !labels.get.contains i || (ts[i]!.role matches .intrinsic))

/-- Raw expansion can already have replaced an explicit hole by the
    name of a surrounding binder. Preserve that substitution across
    the later statement expansion, even when the two names agree. -/
def literal (sources : Array RowOrigin) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token)
    (labels := destinationSites ts) :=
  t.isDelimiter || !(t.role matches .composed _) && !t.text.contains '{' && memberSite sources env ts i labels &&
    if t.role matches .spelling _ then !suppliedName sources t
    else !privateName t.text && !sources[t.sourceLine-1]?.any fun row =>
      row.lookup (t.sourceColumn-1) false fun first width offset =>
        offset == 0 || row.fragment.any fun origin =>
          (origin.copiedHole? (sourceSlice origin.source first width origin.positions) offset).isSome

/-- Offsets count characters, including the terminal of each private address.
    Text between holes is literal, even when it spells a local name. -/
@[specialize] private def foldHoles (t : Token) (f : α → Nat → String → α) (init : α) : α := Id.run do
  let s := t.text
  if s.front == '"' then return init
  let first := if s.front == '`' then (Substitution.quotedEnd s '`' 0).byteIdx else 0
  let mut out := init
  for pos in [first:s.utf8ByteSize] do
    if Lexer.byteAt s pos != Lexer.ascii '{' then continue
    let stop := Substitution.holeEnd s ⟨pos⟩
    if s.get stop == '}' then
      let i := if s.utf8ByteSize == s.length then pos else (s.extract 0 ⟨pos⟩).length
      out := f out i (s.extract ⟨pos⟩ (s.next stop))
  return out

/-- An interpolation can only read columns visible to its issuer. -/
@[inline] def Lexical.columns (lex : Lexical) (env : Substitution.Bindings) (t : Token) :=
  -- A complete private address carries a spelling. Pending suffixes
  -- use a composed role so each hole can retain its own origin.
  if lex.headers.isEmpty || (t.role matches .spelling _) && t.text.front == Identifier.privatePrefix.front then env else
    let select := fun (env : Substitution.Bindings) (i : Nat) (key : String) =>
      let chosen := cellKey key
      let part := if i == 0 then t else component t i
      if key.front == '{' && env.contains chosen && lex.unsupplied part chosen then
        env.erase chosen else env
    if Family.bracedName t.text then select env 0 t.text
    else if t.text.contains '{' then
      let marks := match t.role with | .composed parts => parts | _ => []
      foldHoles t (fun view i key =>
        if (marks.lookup i).any (fun m => m.spelling?.any privateName) then view else select view i key) env
    else match t.role with
      | .composed [(0,m)] => if m.width == t.text.length then select env 0 (firstKey env t) else env
      | _ => env

@[inline] def Lexical.literal (lex : Lexical) (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (t : Token)
    (labels := destinationSites ts) :=
  RowBinding.literal lex.rows env ts i t labels || !lex.headers.isEmpty && match t.role with
  | .ordinary => !t.text.contains '{' && lex.free t (Family.operandKey t.text)
  | .spelling _ | .privateWord .. => lex.before t (firstKey env t lex)
  | .composed [(0,m)] => m.width == t.text.length && !t.text.contains '{' &&
      let key := firstKey env t lex
      if privateName t.text then lex.before t key else lex.free t key
  | _ => false

private def suppliedCell (rows : Array RowOrigin) (site : Site) (value : String) :=
  (assemblyAt? rows site).isSome || rows[site.sourceLine-1]?.any fun row =>
    let col := site.sourceColumn
    (0 :: row.inputOffsets (row.token col) col value.length).any fun k =>
      !((row.token (col+k)).operandUses row (col+k)).isEmpty

/-- Visit the bindings that supply components without moving the
    lexical origin of a name whose first part is literal. -/
private def Lexical.exposedJoin (lex : Lexical) (env : Substitution.Bindings)
    (sites : RowSites) (t : Token) :=
  let marks := match t.role with | .composed parts => parts | _ => []
  foldHoles t (fun found j key =>
    let name := (marks.lookup j).elim key fun m => markedKey m key
    let binder := cellKey name
    found || (lex.binding? env t j key binder).any fun value =>
      (sites.get? binder).all fun origin => suppliedCell lex.rows origin.toSite value) false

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
  let key := cellKey key
  let some name := env[key]? | return t
  if !leading && name != t.text then return t
  if (source.role matches .composed _) && lex.excludes source 0 source.text key then return t
  let some origin := sites.get? key | return t
  let role := if leading && name != t.text then t.role else
    match origin.role with
    | .privateWord key formal => .privateWord key formal
    -- A private root keeps the label without transferring a constructor name.
    | .spelling name => .composed [(0,{width := t.text.length,spelling? := some name})]
    | .opening site => .opening site
    | .ordinary => origin.indices?.elim t.role TokenRole.indexed
  let result := {t.atCell origin.toSite with role}
  if leading && name != t.text then
    let owner? := assemblyAt? lex.rows source.toSite <|> do
      -- Selecting a field or index leaves the supplied root intact.
      guard (!(t.text.startsWith name && ((t.text.toSubstring.drop name.length).front matches '.' | '[')))
      let owner ← (ownerAt? lex.rows source.toSite).bind (·.inputs?)
      guard (lex.exposedJoin env sites source ||
        !sameScope lex.rows source.toSite origin.toSite ||
        (lex.rows[t.line-1]?.bind (·.statement?)).any (·.1 != owner.definition.1))
      return owner.definition
    if let some owner := owner? then return {result with part := .assembled owner.1 owner.2 t.ordinal}
  return result

/-- A colon starts an annotation in a local declaration or worker header. -/
private def annotationAt (ts : Array Token) (colon : Nat) (follows : Bool) (labels : Thunk (Std.HashSet Nat)) : Bool := Id.run do
  if colon == 0 then return false
  if labels.get.contains (colon-1) then return true
  let i := colon+1
  let rhs := i - Logical.Calls.through i (fun j =>
    !(ts[i-1-j]!.text matches ":=" | "=>" | ";" | "<indent>" | "<dedent>")) 0
  unless rhs > 0 && ts[rhs-1]!.text == ":=" do return false
  let some head := workerHead? ts (rhs-1) | return false
  let (_,_,stop,nested) := workerExtent ts (rhs-1) head
  return i < stop && Logical.Layout.Line.headerBody (ts.extract head stop) 1 (follows || nested)

/-- Application lookahead treats explicit counts as numbers. Preserve
    offsets so the selected counts still refer to the original tokens. -/
def typeShape (ts : Array Token) (counts : Array Dimension.Count) : Array Token := Id.run do
  let mut out := ts
  for c in counts do
    if c.owner != c.first then
      for j in [c.first:c.stop] do out := out.set! j (ts[j]!.toSite.token "1")
  return out

/-- An invocation keeps types on its target. A layout instruction takes
    a place and a type. A test stops before the inline branch. -/
def layoutOperand? (ts : Array Token) (j : Nat) (last? : Option Nat := none) : Option (Nat × Nat) := do
  guard (j+3 < ts.size)
  let limit := last?.getD ts.size
  if let some types := Logical.Calls.invokedTypes? ts (Logical.Calls.callee ts j limit) limit then return types
  guard (ts[j]!.text == "type" && ts[j+1]!.text == "." &&
    (Source.LayoutQuery.fromOp? ("type." ++ ts[j+2]!.text)).isSome)
  let arg := j+3
  let stop := last?.getD (Logical.Calls.segmentEnd ts j (some j))
  let first := if ts[arg]!.text == "(" then
      (Logical.Calls.through stop (fun k => ts[k]!.text != ",") (arg+1))+1
    else Logical.Calls.through stop (Logical.Calls.adjacent ts) (arg+1)
  return (first,stop)

/-- Index type positions while crossing complete applications as units.
    A declaration can annotate several groups before its initializer.
    Other colons can label values. -/
def argumentSites (ts : Array Token) (header : Nat) (indented : Bool) (labels := destinationSites ts) : Array Bool :=
  scan header false 0 #[]
where
  scan (i : Nat) (annotation : Bool) (stop : Nat) (sites : Array Bool) : Array Bool :=
    if h : i < ts.size then
      if i < stop then scan (i+1) false stop (sites.set! i true) else
      let t := ts[i]
      if t.text == ":=" && Logical.Layout.Line.functionBody ts (i+1) indented then
        let row := ts.extract (i+1) ts.size
        let end_ := (row.findIdx? (fun token => token.text matches "=>" | "<indent>")).getD row.size
        let first := if row[0]!.text == "move" then 2 else 1
        let names := Logical.workerNames row first
        let sites := names.annotations.foldl (fun marked j =>
          (if marked.isEmpty then Array.replicate ts.size false else marked).set! (i+1+j) true) sites
        scan (i+1+end_) false 0 sites
      else
      let annotation := match t.text with
        | ":=" | "=" | "=>" => false
        -- A default ends one annotation inside a still-active worker.
        | ":" => annotation || annotationAt ts i indented labels
        | _ => annotation
      let stop := if t.text == "<" && !annotation && i > 0 then
        (Parser.applicationEnd ts i ts[i-1]! t).getD 0 else 0
      let sites := if annotation || i < stop then
        (if sites.isEmpty then Array.replicate ts.size false else sites).set! i true else sites
      scan (i+1) annotation stop sites
    else sites
  termination_by ts.size-i

/-- A value call can select an imported function named `type.size`.
    Only the tested and the inline instruction heads select a type. -/
def layoutTypes (ts : Array Token) (kind : Logical.Layout.RowKind) : List (Nat × Nat) :=
  if kind matches .valueArm then [] else
  let first := (Logical.callMarker? ts kind).elim 0 (·+1)
  if first ≥ ts.size then [] else
  let test := (Logical.Calls.testHead? ts first).bind (fun j => layoutOperand? ts j)
  let body := layoutOperand? ts (Logical.Calls.inlineStart ts first ts.size) (some ts.size)
  test.toList ++ body.toList

def typedCounts (ts : Array Token) (indented : Bool) (header := 0) (kind := Logical.Layout.RowKind.statement) :=
  let counts := Dimension.uses ts
  if header == ts.size || counts.isEmpty then counts else
  let layouts := layoutTypes ts kind
  let direct := fun (c : Dimension.Count) => c.owner < header ||
    layouts.any (fun (a,b) => a ≤ c.owner && c.owner < b)
  if counts.all direct then counts else
  let roles := argumentSites (typeShape ts counts) header indented
  counts.filter fun c => direct c || roles[c.owner]?.getD false

/-- A selector after a dot denotes the authored member. -/
@[inline] def resolveCell (ts : Array Token) (i : Nat) (t : Token) : Token :=
  if (t.role matches .privateWord _ none) && i > 0 && ts[i-1]!.text == "." then
    {t with role := .ordinary}
  else t

/-- A column can shadow a private name. The selected operand keeps its own site. -/
@[inline] def selected (lex : Lexical) (sites : RowSites) (env : Substitution.Bindings) (ts : Array Token)
    (i : Nat) (source value : Token) : Token := Id.run do
  if (value.role matches .spelling _) && source.text != value.text then
    return locate sites env source {value with role := .ordinary}
  let chosen := locate sites env source value lex
  -- A substituted suffix can leave the first component at its literal site.
  let changed := source.text != chosen.text && (chosen.part matches .whole)
  let issuer? : Option (String × Nat) := if !changed then none else do
    let owner ← ownerAt? lex.rows source.toSite
    if ts[i+1]?.any (fun (t : Token) => t.text matches "::" | "[") || i > 0 && ts[i-1]!.text == "::" then
      if let some inputs := owner.inputs? then return inputs.definition
    -- A local static word can assemble a name inside an emitted worker.
    guard (source.text.contains '{' && !Family.bracedName source.text && lex.exposedJoin env sites source)
    let (entry,inst) ← lex.rows[source.sourceLine-1]?.bind (·.entry?)
    guard (owner.file == entry.1 && owner.instance? == some inst)
    return entry
  let part := issuer?.elim chosen.part fun site => SourcePart.assembled site.1 site.2 chosen.ordinal
  return {chosen with part}

/-- An ordinary or private spelling with no binding cannot acquire a cell site.
    Ranges and interpolated names can still refer to other keys. -/
@[inline] def unbound (env : Substitution.Bindings) (t : Token) :=
  (t.role matches .ordinary | .spelling _) && !roleMarker t.text && !t.text.contains '{' && !env.contains t.text && t.text.front != '`'

/-- A selector reads the enclosing names. The body reads the shadowed
    bindings until the first dedent or closing delimiter. -/
@[inline] def bindings (ts : Array Token) (outer : Substitution.Bindings)
    (live : List Scope) (i : Nat) (t : Token) (sources : Array RowOrigin) : Substitution.Bindings :=
  match live with
  | [] => outer
  | s::_ =>
    if i >= s.body then
      if s.worker?.any (fun worker => worker.contains i || interpolated sources t) then s.outer else s.inner
    else if i < s.binder || i >= s.selector then s.outer
    else if i+1 == s.selector then if t.text == "in" then {} else s.outer
    else if ts[i-1]!.text == "{" then {} else s.inner

/-- A contract supplied by a cell retains its lexical module. -/
@[noinline] private def contractToken (lex : Lexical) (env : Substitution.Bindings)
    (ts : Array Token) (i : Nat) (t : Token) :=
  let view := lex.columns env t
  if lex.literal view ts i t then t else
    resolveCell ts i (selected lex lex.cells view ts i t (token view t lex))

private def inheritedName? (roles : List Token) (label : String) : Option String := do
  guard (!roles.any fun t => t.operandName.unquoted.text == label)
  return if privateName label then label else Surface.spellName (Source.memberName label)

/-- Names written in a worker head bind before selecting a static row.
    A type annotation and an explicit interpolation still see the row. -/
private def workerScope (lex : Lexical) (ts : Array Token) (i : Nat)
    (outer : Substitution.Bindings) (edit : Bool) : Option Scope := do
  let head ← if edit then some i else workerHead? ts i
  let contextual := !edit && ts[head+1]?.any (fun t => t.line != ts[head]!.line || t.text == "=>")
  guard (contextual || overlapsWorker ts head outer)
  let (start,column,stop,nested) := workerExtent ts i head
  let row := (ts.extract head stop).push (ts[head]!.toSite.token "<eof>")
  let ⟨roles,annotations,inherits,_⟩ ← if edit then do
    guard (nested && ts[start]!.text == "edit")
    -- The resident binds inside the edit. Its destinations and failure
    -- branch are selected in the surrounding procedure.
    let exits := (row.findIdx? (fun t => t.text matches "->" | "else")).getD row.size
    let ⟨inputs,types,_,_⟩ := Logical.workerNames (row.extract 0 exits) 1
    some (Logical.WorkerNames.mk inputs (types ++ List.range' exits (stop-head-exits)) false [])
  else Logical.workerHeader? row 0 nested
  let names := roles.filterMap fun t => do
    let name := Family.operandKey t.placeKey.text
    guard (outer.contains name && !name.contains '{' && !suppliedName lex.rows t && !lex.free t name)
    -- A role supplied inside a heading can still select its own column.
    if let some row := lex.rows[t.sourceLine-1]? then
      if let .bound _ (some _) (_+1) := row.token t.sourceColumn then
        let home := fun (s : Token) => ((ownerAt? lex.rows s.toSite).bind (·.inputs?)).map (·.definition)
        guard (home ts[head+1]! == home t)
    return name
  let inherited := if !inherits then [] else
    let header := (ts.extract start head) ++ row
    lex.workerRoles <| header.mapIdx fun offset t =>
      let j := start+offset
      if j ≤ head || annotations.contains (j-head) then contractToken lex outer ts j t else t.operandName
  -- A private slot hides only columns visible to the worker’s author.
  let author := (lex.rows[ts[head]!.line-1]?.bind (·.literal?)).bind (·.inputs?)
  let names := names ++ inherited.flatMap fun (name,slot) =>
    (inheritedName? roles name).elim [] fun spelling =>
      let key? := (author.bind (·.find? spelling)).map (privateSymbol ∘ SuppliedInput.text)
      (spelling :: key?.toList).filter fun key => outer.contains key &&
        (slot == name || author.all (fun a => visible lex.rows lex.headers a.definition key))
  guard (!names.isEmpty)
  let inner := names.foldl (·.erase ·) outer
  return ⟨column,head,head,head+1,outer,inner,none,0,some (.ofList (annotations.map (· + head)))⟩

@[inline] def descend (ts : Array Token) (env : Substitution.Bindings)
    (live : List Scope) (i : Nat) (head : String) (lex : Lexical) : List Scope :=
  if head == "static" && !env.isEmpty then
    (nestedScope ts i env).elim live (· :: live)
  else if (head == ":=" || head == "as" && ts[i-1]?.any (·.text == "]")) && !env.isEmpty then
    (workerScope lex ts i env (head == "as")).elim live (· :: live)
  else live

abbrev InnerRows := Array (Option Substitution.Bindings)

/-- Only a nested selection in a shadowed scope needs an override. -/
@[inline] def remember (scopes : InnerRows) (size i : Nat) (t : Token)
    (stack : List Scope) (env : Substitution.Bindings) :=
  if !stack.isEmpty && t.text == "static" then
    (if scopes.isEmpty then Array.replicate size none else scopes).set! i (some env)
  else scopes

/-- A selected operand cannot become grammar, even if its spelling
    is unchanged. Lexical tokens outside the selection pass through. -/
@[inline] def Lexical.emit (lex : Lexical) (env : Substitution.Bindings) (source value : Token) :=
  {value with lexical := value.lexical && source.lexical && value.text == source.text &&
    !env.contains (cellKey (firstKey env source lex))}

/-- Bind in source order and retain the scope of each nested selection. -/
def walk (ts : Array Token) (outer : Substitution.Bindings) (i : Nat)
    (stack : List Scope) (out : Array Token) (sites : RowSites := none) (lex : Lexical := {})
    (scopes : InnerRows := #[]) (labels := destinationSites ts) : Array Token × InnerRows :=
  if h : i < ts.size then
    let t := ts[i]
    let live := if stack.isEmpty then [] else active ts i t stack
    let sources := lex.rows
    let env := bindings ts outer live i t sources
    let skip := unbound env t
    let view := if skip then env else lex.columns env t
    let plain := skip || lex.literal view ts i t labels
    let value := if plain then t else token view t lex
    let next := descend ts env live i t.text lex
    let place := if plain then t else selected lex sites view ts i t value
    let emitted := if plain then t else lex.emit view t (resolveCell ts i place)
    walk ts outer (i+1) next (out.push emitted) sites lex (remember scopes ts.size i emitted stack env) labels
  else (out,scopes)
termination_by ts.size-i

/-- A nested selector reads the current row. Its body still has the
    authored operands, including any formal bound by a later worker. -/
structure Context where
  template : Array Token
  env : Substitution.Bindings
  scopes : InnerRows
  lexical : Lexical

private structure SelectedWorker where
  begin_ : Nat
  end_ : Nat
  site : Site
  author : RowOrigin
  slots : Thunk (Std.HashMap String String)
  written : Thunk (Std.HashSet String)

private def workerSelection? (tables : Family.Scope) (ts : Array Token) (i : Nat) : Option SelectedWorker := do
  let head ← workerHead? ts i
  let author ← tables.sites[ts[head]!.line-1]?
  guard (!author.caller.isEmpty)
  let (start,column,stop,nested) := workerExtent ts i head
  let row := (ts.extract head stop).push (ts[head]!.toSite.token "<eof>")
  -- Only an authored pending read can require the selected contract.
  let slots := Thunk.mk fun _ => Id.run do
    unless Logical.Layout.Line.headerBody row 1 nested do return {}
    let labels := tables.workerRoles ((ts.extract start head) ++ row)
    return labels.foldl (init := ({} : Std.HashMap String String)) fun slots (label,slot) =>
      slots.insert (Family.bindingName label) slot
  let body := (row.findIdx? (·.text == "=>")).elim stop fun j => head+j+1
  let end_ := if nested then Logical.Rows.indented ts column stop else stop
  let written := Thunk.mk fun _ => Std.HashSet.ofList
    ((Logical.workerNames row 1).roles.map fun t => t.operandName.unquoted.text)
  return ⟨body,end_,ts[head]!.toSite,author,slots,written⟩

private def SelectedWorker.lookup (w : SelectedWorker) (i : Nat) (ref : WorkerSource) : Option (String × WorkerRead) := do
  guard (i >= w.begin_ && ref.statement? == w.author.statement? &&
    ref.instance? == w.author.instance? && ref.file? == w.author.file)
  return (← w.slots.get[ref.key]?,⟨w.site.line,ref.alias?⟩)

private def workerRead? (live : List SelectedWorker) (i : Nat) (row : RowOrigin) (column : Nat) :
    Option (WorkerSource × String × WorkerRead × Site) := do
  let refs := (row.token column).workers row column
  guard (!refs.isEmpty)
  live.findSome? fun w => refs.findSome? fun ref => do
    let (slot,read) ← w.lookup i ref
    -- A range offers a role even if the caller supplied a different spelling.
    guard (ref.alias?.isSome || slot != Source.memberName ref.key || !w.written.get.contains slot)
    return (ref,slot,read,w.site)

/-- Rebinding supplies a worker operand, never a new constructor name. -/
abbrev WorkerWord := {value : Token // value.constructorName = none}

/-- A selected role inside a name contributes its spelling, not its slot.
    Only a replacement at the start can change the name's provider. -/
private def workerName (live : List SelectedWorker) (i : Nat) (row : RowOrigin)
    (t bound : Token) (parts : LocalMarks) (pending : Option Context) : Option WorkerWord := Id.run do
  let mut names : Std.HashMap Nat String := {}
  let mut root := {bound with text := t.text}
  for (start,mark) in parts do
    let some (ref,_,_,site) := workerRead? live i row (component t start).sourceColumn | continue
    unless ref.offset == 0 && ref.width == mark.width do continue
    if start == 0 then
      root := t.atCell site
      -- Changing the provider does not give the assembling fragment
      -- permission to read an equally named place in the caller.
      if let some issuer := row.statement? then
        root := {root with part := .assembled issuer.1 issuer.2 t.ordinal}
    names := names.insert start (Source.memberName ref.key)
  if names.isEmpty then return none
  -- Use authored offsets for every lookup, even if a replacement
  -- changes length. Inserted text must never be scanned for columns.
  let env := pending.elim {} fun p => p.lexical.columns p.env t
  let word := compose root parts (fun text => if text.contains '{' then bindName env text else text)
    fun start mark original =>
      match names[start]? with
      | some name => (name,false)
      | none => pending.elim (original,true) fun p => bindComponent env t p.lexical start mark original
  have fresh (marks : LocalMarks) (text : String) :
      ({root with text,role := if marks.isEmpty then .ordinary else .composed marks.reverse} : Token).constructorName = none := by
    split <;> rfl
  return some ⟨word,fresh _ _⟩

abbrev WorkerEdits := Std.HashMap Nat (Option WorkerWord)

/-- A contract chosen by a static cell is known only inside that copy.
    Earlier lexical roles continue to govern its selector. -/
private def workerEdits (pending : Option Context) (tables : Family.Scope) (tokens : Array Token) : WorkerEdits := Id.run do
  let mut edits := {}
  if tables.sites.isEmpty || !tokens.any (·.text == "fn") then return edits
  let mut live := []
  let mut nested := 0
  let mut body := 0
  for i in [:tokens.size] do
    let t := tokens[i]!
    live := live.dropWhile fun (w : SelectedWorker) => i >= w.end_
    if i >= nested then
      if t.text == "static" && tokens[i+1]?.any (fun a => a.text matches "for" | "expand") then
        body := Logical.Rows.stop tokens i tokens.size
        nested := Logical.Rows.indented tokens t.column body
      else if t.text == ":=" then
        if let some w := workerSelection? tables tokens i then live := w :: live
    if live.isEmpty || t.isDelimiter || t.text == ";" then continue
    -- An earlier selection may already have moved the operand to a cell.
    let bound := t
    let t := (pending.bind (·.template[i]?)).getD bound
    let some row := tables.sites[t.sourceLine-1]? | continue
    unless row.fragment.isSome do continue
    let whole := workerRead? live i row t.sourceColumn
    if let .composed parts := t.role then
      -- A whole argument may itself contain an interpolated call head.
      -- In that case replace its head and continuations together.
      if parts.any (fun p => p.2.width < t.text.length) &&
          !whole.any (fun r => r.1.width >= r.1.offset + t.width) then
        -- A nested selector sees this row, but its body must still
        -- be able to shadow every component not bound by the worker.
        let context := if body <= i && i < nested then none else pending
        if let some name := workerName live i row t bound parts context then edits := edits.insert i (some name)
        continue
    let some (ref,slot,read,_) := whole | continue
    if ref.offset != 0 then
      edits := edits.insert i none
    else
      let key := ref.key
      let text := if transferWord t.text then t.text else if transferWord key then "`" ++ key ++ "`" else key
      edits := edits.insert i (some ⟨{t with text,role := .privateWord slot (some read)},rfl⟩)
  return edits

def WorkerEdits.order (edits : WorkerEdits) (size : Nat) :=
  (Array.ofFn (fun i : Fin size => i)).filter fun i => !edits[i.val]?.any Option.isNone

def WorkerEdits.word (edits : WorkerEdits) (i : Nat) (t : Token) :=
  match edits[i]?.join with
  | some ⟨word,_⟩ =>
    -- The template and the bound copy share a lexical provider but
    -- each keeps its own printed sibling position.
    let part := if word.ordinal == t.ordinal then word.part else (t.atCell word.toSite).part
    {t with text := word.text, role := word.role, sourceLine := word.sourceLine,
            sourceColumn := word.sourceColumn, part}
  | none => t

/-- One supplied expression can yield several tokens. Retain its first
    site for the worker's role and apply the same order to pending rows. -/
def WorkerEdits.apply (edits : WorkerEdits) (pending : Option Context) (ts : Array Token) :=
  if edits.isEmpty || ts.isEmpty then (pending,ts) else
  let order := edits.order (ts.size-1)
  let bound := order.map fun i => edits.word i.val ts[i.val]!
  let next := pending.map fun p =>
    {p with template := order.map fun i => edits.word i.val p.template[i.val]!,
            scopes := if order.size+1 == ts.size then p.scopes else order.filterMap fun i => p.scopes[i.val]?}
  (next,bound.push ts.back!)

def rebind (pending : Option Context) (tables : Family.Scope) (tokens : Array Token) :=
  (workerEdits pending tables tokens).apply pending tokens

abbrev Context.sites (p : Context) := p.lexical.cells

def Context.inside (c : Context) (i : Nat) :=
  {c with env := (c.scopes[i]?.join).getD c.env}

/-- The nested selector sees the outer row. Read its body from the
    authored tokens so an already selected value cannot become a binder. -/
def Context.body (p : Context) (first count : Nat) :=
  Array.ofFn fun j : Fin count => p.template[first+j.val]!

def columns (parent : Option Context) (f : Family) (row : Array String × Nat) (width : Nat := 0) : Substitution.Bindings × RowSites :=
  match parent with
  | none =>
    let env := Substitution.environment f.names row.1
    (env,f.origins row.2 env)
  | some p =>
    let sites := f.nestedSites row.2 p.sites width
    (Substitution.addColumns p.env f.names row.1,sites)

def lexical (parent : Option Context) (tables : Family.Scope) (names : Array String) (line : Nat) : Lexical :=
  let headers := if tables.sites.isEmpty then [] else (names,line) :: parent.elim [] (·.lexical.headers)
  {rows := tables.sites,headers,workerRoles := tables.workerRoles}

@[inline] def apply (parent : Option Context) (f : Family) (row : Array String × Nat)
    (template : Array Token) (lex : Lexical) : Array Token × Context :=
  let (env,sites) := columns parent f row template.size
  let lex := {lex with cells := sites}
  let (bound,scopes) := walk template env 0 [] (Array.mkEmpty template.size) sites lex
  (bound,⟨template,env,scopes,lex⟩)

/-- Select each row in source order. Statement and operand readers
    share the authored template, indentation and enclosing columns. -/
@[inline] abbrev foldM (outer : Option Context) (i line first : Nat) (source : Array Token) (removed : Nat)
    (f : Family) (tables : Family.Scope) (out : α)
    (visit : α → Nat → Array Token → Context → Except String α) :=
  let parent := outer.map (·.inside i)
  let raw := parent.elim source fun p => p.body first source.size
  let template := dedent (rowTemplate raw) removed
  let lex := lexical parent tables f.names line
  let step := fun acc index row =>
    let (bound,context) := apply parent f (row,index) template lex
    visit acc index bound context
  -- A singleton can release the enclosing template before visiting its only copy.
  if one : f.rows.size = 1 then step out 0 f.rows[0]
  else Analysis.Indexed.foldlArrayM f.rows out step

end RowBinding
end Vive.Surface.Frame
