-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Lsp.LanguageFeatures
import Vive.Identifier.Qualified
import Vive.Editor.Document
import Vive.Editor.Properties
import Vive.Surface.Syntax
import Vive.Surface.Authoring.Definition
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.OperationSyntax
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Driver.FrameSignature

namespace Vive.Editor

open Lean (Json toJson)
open Lean.Lsp (Location Range Position SymbolKind)
open Surface (Token)

structure Presentation where
  detail : String
  parameters : Array String := #[]
  deriving Inhabited

structure Symbol where
  name : String
  /-- The declaration key before a local spelling abbreviates it. -/
  target : String := name
  /-- Two packages may instantiate the same member at one family header. -/
  worker? : Option String := none
  /-- The issuing package can also project this instance in its source file. -/
  sharedBody : Bool := false
  /-- Calls to two expansions can spell the same label at a shared header. -/
  callee? : Option String := none
  kind : SymbolKind
  location : Option Location := none
  range : Range := (location.map (·.range)).getD default
  /-- Navigation only needs the location. Share the rendered signature
      between hover, completion and signature help when requested. -/
  presentation : Thunk Presentation := .pure default
  /-- Written formal names with a flag for explicit type annotations. -/
  formalSites : Thunk (Std.HashMap String (Location × Bool)) := .pure {}
  typeName : String := ""
  placeType? : Option Core.Ty := none
  lexical? : Option Surface.Frame.Callable := none

def Symbol.detail (s : Symbol) := s.presentation.get.detail

def Symbol.parameters (s : Symbol) := s.presentation.get.parameters

def Document.symbolAt (d : Document) (name : String) (ts : Token × Token) (kind : SymbolKind) (detail : String) : Symbol :=
  {name,kind,location := some (d.atSpan ts),presentation := .pure {detail}}

def Document.symbol (d : Document) (t : Token) (kind : SymbolKind) (detail : String) : Symbol :=
  d.symbolAt t.unquoted.text (t,t) kind detail

abbrev Symbols := Std.HashMap String Symbol
abbrev SymbolLookup := String → Option Symbol
structure WorkerInvocation where
  provider : Document
  worker : String
  stop : Nat × Nat
  exported? : Option Nat

structure InputSites where
  places : Std.HashMap String Location
  caller? : Option Surface.Frame.Substitution.Bindings
  qualifier : String
  logical : Option Source.LogicalCall
  /-- Local workers inherit the declaring procedure's signature scope. -/
  localFields : Nat × Nat → Source.Signature → Std.HashMap String Location
  /-- A statement's invocations share the sites of its explicit parameters. -/
  fragment : Thunk Symbols := .pure {}
  operands : Thunk (Std.HashMap (Nat × Nat) (String × Option String)) := .pure {}
  invocation? : Option WorkerInvocation := none

abbrev SuppliedSites := Std.HashMap (String × Nat × String) InputSites

structure Binding where
  symbol : Symbol
  scope : Range

private def qualifiedVerb (ts : Array Token) (j : Nat) :=
  ts[j+1]?.any (·.text == ".") && ts[j+3]?.any (fun t => t.text == "(" || nameToken t) &&
    Surface.Frame.primitiveName (ts[j]!.text ++ "." ++ ts[j+2]!.text)

open Surface.Frame in
private def Document.wireSites (d : Document) (row : Array Token) (j : Nat)
    (sites : Std.HashSet Position) : Std.HashSet Position := Id.run do
  let mut sites := sites
  let verb := row[j]!.text
  if verb == "read" || verb == "write" then
    -- A layout follows the offset or the preceding group of fields.
    let mut next := j+1
    for k in [j+1:row.size] do
      if k < next || !(row[k]!.text matches "[" | "(") then continue
      next := (elementEnd? row k []).getD row.size + 1
      if let some t := row[next]? then
        if row[next+1]?.any (·.text == "(") && (Core.PackedFormat.scalar? t.unquoted.text).isSome then
          sites := sites.insert (d.start t)
  else if verb == "bytes" || verb == "slice" then
    unless j+2 < row.size && row[j+1]!.text == "." do return sites
    let op := verb ++ "." ++ row[j+2]!.text
    unless Callables.byteAccess op || op == "slice.read" do return sites
    let tokens := Logical.placeCalls ((row.extract j row.size).push (row.back!.toSite.token "<eof>"))
    let read := Surface.Parser.parens Surface.Parser.argument
    let some (args,_) := (read.finish {path := d.path,tokens,pos := 3}).toOption | return sites
    let words := op :: args.toList.map fun a => a.bareName?.elim "" (·.text)
    for (a,k) in args.toList.zipIdx do
      unless Source.operandRole words (k+1) == .selector do continue
      match a with
      | .field (.name t) _ | .field (.field _ t) _ =>
        -- Mark the selector after the layout name. Both names have declarations.
        sites := sites.insert (d.stop t)
      | _ =>
        if let some t := a.bareName? then
          if (Core.PackedFormat.scalar? t.unquoted.text).isSome then sites := sites.insert (d.start t)
  return sites

open Surface.Frame.Logical Surface.Frame.Logical.Layout in
/-- Syntax can share its spelling with a declaration. Read complete
    authored statements, including fragments and inline success branches. -/
private def Document.syntaxSites (d : Document) : Std.HashSet Position := Id.run do
  let mut sites := {}
  let mut arms : MatchStack := []
  let mut enters := false
  let mut next := 0
  for n in [:d.rows.size] do
    if n < next || d.rows[n]!.isEmpty then continue
    let (row,stop) := Surface.Authoring.continuedRow d.rows n
    next := stop
    let col := row[0]!.column
    arms := armsAt col arms
    if enters then arms := (col,.arm) :: arms
    let first := (Line.arrow row (rowKind col arms)).elim 0 (·+1)
    enters := Line.word row first "match" && Line.pending (row.extract first row.size) false
    if first == row.size then continue
    let head := Calls.inlineStart row first row.size
    let stop := Calls.through row.size (Calls.adjacent row) (head+1)
    let k := if Line.word row (stop-1) ":" then stop else head
    -- A tested operation and its inline success branch can each name a verb.
    for j in k :: (Calls.testHead? row first).toList do
      if qualifiedVerb row j then
        sites := (sites.insert (d.start row[j]!)).insert (d.start row[j+2]!)
      if j < row.size then sites := d.wireSites row j sites
    let start := if Line.word row k "pub" then k+1 else k
    if row[start]?.any (fun t => t.text matches "type" | "let" | "locals") then
      for c in Surface.Frame.Dimension.uses row false do
        let t := row[c.first]!
        if c.isPrefix t then sites := sites.insert (d.start t)
    -- In `if flag then else else else` only the middle `else` is syntax.
    let block := (row[0]!.text matches "if" | "else") && Line.pending row false
    let head := if row[0]!.text == "else" then 1 else 0
    if block then sites := sites.insert (d.start row[0]!)
    for j in [:row.size] do
      if row[j]!.text != "if" then continue
      if block && j == head then
        sites := sites.insert (d.start row[j]!)
        if let some k := Line.transfer (row.extract j row.size) true false then
          if Line.word row (j+k) "then" then sites := sites.insert (d.start row[j+k]!)
      else
        let tokens := row.push {row.back! with text := "<eof>"}
        let read := fun pos => ((Surface.expression 1).finish {path := d.path,tokens,pos}).toOption
        let some (_,yes) := read (j+1) | continue
        unless Line.word row yes.pos "then" do continue
        let some (_,no) := read (yes.pos+1) | continue
        unless Line.word row no.pos "else" do continue
        for k in [j,yes.pos,no.pos] do sites := sites.insert (d.start row[k]!)
  return sites

/-- Keep each name's bindings in shadowing order. -/
abbrev Bindings := Std.HashMap String (List Binding)

def Bindings.push (m : Bindings) (b : Binding) : Bindings :=
  m.alter b.symbol.name fun bs => some (b :: bs.getD [])

structure Catalog where
  family : Symbol
  labels : Thunk (Std.HashMap String Token)
  member : String → Token → Symbol
  columns : Thunk (Std.HashMap String Symbol)

def Catalog.member? (c : Catalog) (key : String) := (c.labels.get[key]?).map (c.member key)

structure Catalogs where
  names : Std.HashMap String Catalog := {}
  /-- One representative per authored declaration, keyed by its last row. -/
  rows : Std.TreeMap Nat Catalog := {}
  tokens : Array Token := #[]
  tables : Std.HashMap String Catalog := {}

def Catalogs.isEmpty (c : Catalogs) := c.names.isEmpty && c.tables.isEmpty

/-- A procedure's original name is scoped to the module that issued it. -/
abbrev BodyKey := String × String
abbrev ScopedPlaces := Std.HashMap BodyKey (List Source.ScopedPlace)

structure BodySites where
  methods : Std.HashMap Position Symbol := {}
  aliases : Thunk Source.Symbols := .pure {}
  places : ScopedPlaces := {}
  fragments : Thunk ScopedPlaces := .pure {}
  workerHeaders : Thunk (Std.HashMap Nat (Nat × Nat)) := .pure {}
  calls : Std.HashMap BodyKey (Std.HashMap (Nat × Nat) String) := {}

structure FrameSites where
  locals : Bindings := {}
  /-- Each projected worker extends the same occurrence map while reading
      its original bindings. Share unchanged branches across these updates. -/
  computed : Std.TreeMap String (List (Token × Binding)) := {}
  /-- Built-in type uses and encoding operations selected by the frame. -/
  builtinSites : Std.HashSet Position := {}

structure Index where
  doc : Document
  syntaxSites : Thunk (Std.HashSet Position) := doc.syntaxSites
  files : Std.HashMap String String := {}
  globals : Symbols := {}
  fields : Std.HashMap String Symbols := {}
  shapes : Surface.Frame.RecordShapes := {}
  properties : PropertyScope := {}
  calls : Surface.Frame.Callables := {}
  typeNames : Std.HashMap String String := {}
  supplied : Thunk SuppliedSites := .pure {}
  sites : Thunk FrameSites := .pure {}
  /-- Type declarations hidden by procedures of the same spelling. -/
  hiddenTypes : Symbols := {}
  prefixes : Array (Nat × String) := #[]
  families : Std.HashMap String Symbols := {}
  /-- Each imported path selects one provider over its entire authored span. -/
  modulePaths : Std.HashMap Position Binding := {}
  /-- Bindings from the first expansion of each generated row. -/
  templates : Thunk (Std.HashMap Nat Surface.Frame.Substitution.Bindings) := .pure {}
  /-- Procedures in this file instantiated in another module of the project. -/
  issued : Std.HashMap String Symbols := {}
  lowered : Thunk BodySites := .pure {}
  error : Option String := none
  /-- On rejection, resolve related rows against the captured import closure. -/
  diagnosticDocs : Std.HashMap String Document := {}
  codes : Catalogs := {}

instance : Inhabited Index := ⟨{doc := default}⟩

@[inline] def Index.methodSites (i : Index) := i.lowered.get.methods
@[inline] def Index.locals (i : Index) := i.sites.get.locals
@[inline] def Index.computed (i : Index) := i.sites.get.computed
@[inline] def Index.builtinSites (i : Index) := i.sites.get.builtinSites

def Index.supplied? (i : Index) (s : Symbol) : Option InputSites := do
  let loc ← s.location
  i.supplied.get[(loc.uri,loc.range.start.line+1,s.worker?.getD (Identifier.short s.target))]?

def Index.withLocals (i : Index) (locals : Bindings) : Index :=
  {i with sites := .pure {i.sites.get with locals}}

def Index.add (i : Index) (name : String) (s : Symbol) : Index :=
  {i with globals := i.globals.insert name s}

def Index.bind (i : Index) (s : Symbol) (scope : Range) : Index :=
  i.withLocals (i.locals.push ⟨s,scope⟩)

/-- Compute replacement ranges only for a body edit. Ordinary navigation
    needs no additional pass over the source. -/
def Index.bodies (i : Index) : Std.HashMap String Range :=
  let doc := Surface.Authoring.Document.ofString i.doc.map.source
  (doc.bodies i.doc.rows).fold (fun out _ (name,_,body) => out.insert name.text (i.doc.span body)) {}

def Document.fileScope (d : Document) : Range := ⟨⟨0,0⟩,⟨d.rows.size,0⟩⟩

def contains (r : Range) (p : Position) : Bool := r.start ≤ p && p < r.end

/-- A reopened namespace uses the same short names. Its interval ends
    at the next header that changes the qualifier. -/
def Index.familyAt (i : Index) (p : Position) : Symbols :=
  let n := Analysis.partitionPoint i.prefixes (fun row => row.1 ≤ p.line + 1)
  if n == 0 || p.line ≥ i.doc.rows.size then {} else i.families.getD i.prefixes[n-1]!.2 {}

def Bindings.latest (p : Position) (bs : List Binding) :=
  (bs.find? (fun b => contains b.scope p)).map (·.symbol)

def Index.scope (i : Index) (p : Position) : Symbols :=
  i.locals.fold (fun visible name bs => (Bindings.latest p bs).elim visible (visible.insert name))
    (i.globals.union (i.familyAt p))

def Index.visible? (i : Index) (p : Position) (name : String) : Option Symbol :=
  i.locals[name]?.bind (Bindings.latest p) <|> ((i.familyAt p)[name]? <|> i.globals[name]?)

structure Callee where
  key : String
  symbol : Symbol
  receiver : Bool := false

def Callee.frame? (c : Callee) (calls : Surface.Frame.Callables) :=
  c.symbol.lexical? <|> calls.find? c.key

@[inline] def Index.localKind? (i : Index) (kind : SymbolKind) (p : Position) (name : String) :=
  i.locals[name]?.bind fun bs =>
    (bs.find? (fun b => b.symbol.kind == kind && contains b.scope p)).map (·.symbol)

/-- A selected receiver keeps the caller's import alias. A namespace
    abbreviation keeps its full declaration key. -/
@[inline] def Index.localCallee (i : Index) (name : String) (s : Symbol) (generated := true) : Callee :=
  let receiver := generated && name.contains '.' && !i.globals.contains name
  {key := if receiver then s.name else s.target, symbol := s, receiver}

@[inline] def Index.authoredCall? (i : Index) (p : Position) (name : String) : Option Callee :=
  let local_ := i.localKind? .function p name <|> (i.familyAt p)[name]?
  local_.map (fun s => i.localCallee name s) <|>
    ((i.globals[name]?).filter (·.kind == .function)).map fun s => {key := name, symbol := s}

def Index.callee? (i : Index) (p : Position) (name : String) : Option Symbol :=
  (i.authoredCall? p name).map (·.symbol)

def Symbol.declaredAt (s : Symbol) (d : Document) (p : Position) :=
  s.location.any fun loc => loc.uri == d.uri && contains loc.range p

open Surface in
/-- Use the expression reader's selection rules, including type arguments
    and quotes on either component. Signature help needs only the opening. -/
private def intrinsicCall : Parse Bool := do
  let first ← peek
  let root ← Parser.applicationName (← identifier)
  let mut members := #[]
  if ← accept "." then members := #[← Parser.applicationName (← identifier)]
  unless ← accept "(" do return false
  let target := (← get).expressionTarget first root members
  return target.isIntrinsic || (target.role matches .fromBits _)

def Index.valueOperation (i : Index) (t : Token) (name : String)
    (encoding? : Token → String → Bool → Option String := fun _ _ _ => none) : Bool := Id.run do
  if !i.builtinSites.isEmpty && i.builtinSites.contains (i.doc.start t) then return true
  let row := i.doc.row t.line
  let j := Analysis.partitionPoint row (fun next => next.column < t.column)
  if (name == "prefix" || (Core.PackedFormat.scalar? name).isSome || t.text matches "if" | "then" | "else" ||
      qualifiedVerb row j || (j ≥ 2 && qualifiedVerb row (j-2))) &&
      i.syntaxSites.get.contains (i.doc.start t) then return true
  unless row[j+1]?.any (fun next => next.text matches "(" | "<" | ".") do return false
  let pos := pathStart row j
  if pos > 0 && row[pos-1]!.text == "invoke" then return false
  let tokens := if (Source.LayoutQuery.fromCall? name).isSome then
      (Surface.Authoring.continuedRow i.doc.rows (t.line-1)).1 else row
  unless (intrinsicCall.finish {tokens,pos,path := i.doc.path,encoding?}).toOption.any Prod.fst do return false
  let p := i.doc.start t
  return !(i.callee? p name).any (·.declaredAt i.doc p)

/-- A numeric type keeps its primitive meaning under a namespace.
    The declaration and explicit type applications still name the worker. -/
def Index.numericType (i : Index) (p : Position) (t : Token) (key : String) :=
  !i.families.isEmpty && Core.primitiveConversion key && (i.familyAt p)[key]?.any fun s =>
    !s.declaredAt i.doc p &&
    !(i.doc.row t.line).any (fun next => next.column == t.endColumn && next.text == "<")

def Index.tokenScope (i : Index) (p : Position) (t : Token) (word : String)
    (names : SymbolLookup) : SymbolLookup := fun key => do
  let s ← names key
  if key != word then return s
  if i.numericType p t key then guard (s.kind != .function && !i.doc.isCallee t)
  -- At a declaration, its authored site wins over a file-wide qualifier.
  if s.kind == .module then
    if let some decl := i.globals[key]? then
      if decl.declaredAt i.doc p then return decl
  if (s.kind == .variable || s.kind == .module) && i.doc.isCallee t then
    if let some decl := i.callee? p key <|> i.localKind? .typeParameter p key <|> i.globals[key]? then return decl
    guard (!Core.reservedTypeName key)
  return s

def recordName : Core.Ty → String
  | .ref t => recordName t
  | .packedBytes _ (.packet id) => id.val
  | .named n _ => n
  | t => if Surface.Frame.Callables.byteStorage t then "bytes" else t.spelling

def placeDetail (types : Surface.Frame.TypeNames) (name ty : String) :=
  Surface.spellType name ++ ": " ++ Surface.spellType (types.resolve ty)

def Symbol.withPlace (s : Symbol) (ty : Core.Ty) :=
  {s with typeName := recordName ty, placeType? := some ty}

private def builtinLayout? (ty : Core.Ty) (field : String) : Option Core.Ty :=
  if field == "bytes" && ty.packedFormat?.isSome then some .bytes
  else (Core.PackedFormat.scalar? field).map (.packedBytes false)

/-- Built-in layouts and measurements have no source declaration. -/
def builtinByteMember (ty : Core.Ty) (field : String) :=
  Surface.Frame.Callables.byteMeasure ty field || (builtinLayout? ty field).isSome

/-- A layout can receive another selector without naming a declaration. -/
def Symbol.layoutReceiver? (s : Symbol) (field : String) : Option Symbol := do
  let ty ← s.placeType?
  guard (Surface.Frame.Callables.byteStorage ty)
  let view ← builtinLayout? ty field
  return Symbol.withPlace {name := field,kind := .variable} view

private def visibleMember (key : String) (ty : Option Core.Ty) (field : String) :=
  key != "bytes" || !builtinByteMember (ty.getD .bytes) field

/-- Each accessible field keeps its declaration site. Its type is the
    one seen through this particular receiver, including nested places. -/
def Index.memberView (i : Index) (receiver : Option Core.Ty) : Symbol → Symbol :=
  let params := do
    let .named name args := (← receiver).referent | none
    guard (!args.isEmpty)
    let r ← Core.findDecl? i.properties.records Core.Record.name name
    return r.params.zip args
  fun field => match params,field.placeType? with
    | some bindings,some declared =>
      let ty := declared.subst bindings
      let detail := placeDetail i.typeNames field.name ty.spelling
      {field.withPlace ty with presentation := .pure {detail}}
    | _,_ => field

private def Index.directField? (i : Index) (receiver : Option Core.Ty) (record_ key : String) : Option Symbol := do
  let field ← (← i.fields[record_]?)[key]?
  guard (visibleMember record_ receiver key)
  return i.memberView receiver field

/-- Walk the same stored path as lowering. Each step needs a readable
    field, including the child through which a name was selected. -/
def Index.selectedParent? (i : Index) (receiver : Core.Ty) (key : String) : Option Core.Ty := do
  guard (i.shapes.selectedNames.contains key)
  let owner ← i.shapes.owner? receiver.spelling (.field key)
  let mut ty := receiver
  if owner.resident.isSome then
    let .cell elem := receiver.referent | none
    ty := elem
  if let some child := owner.child then
    ty ← (← i.directField? (some ty) (recordName ty) child).placeType?
  return ty

def Index.selectedField? (i : Index) (receiver : Core.Ty) (key : String) : Option Symbol := do
  let ty ← i.selectedParent? receiver key
  i.directField? (some ty) (recordName ty) key

def Index.typedField? (i : Index) (ty : Core.Ty) (key : String) :=
  i.directField? (some ty) (recordName ty) key <|> i.selectedField? ty key

private def packetView (ty : Core.Ty) := ty.packedFormat? matches some (.packet ..)

/-- An existing packet member wins over a layout of the same name. -/
def Index.packetLayout? (i : Index) (owner : Option Symbol) (field : String) : Option Symbol := do
  let ty ← (← owner).placeType?
  guard (packetView ty && !builtinByteMember ty field)
  (← i.fields["bytes"]?)[field]?

def Index.dotted? (i : Index) (visible : SymbolLookup) (name : String) (receiver : Bool) : Option Symbol := do
  unless receiver do
    if let some s := visible name then return s
  let base :: fields := name.splitOn "." | none
  walk base (visible base) fields
where
  walk (path : String) (owner : Option Symbol) : List String → Option Symbol
    | [] => owner
    | f :: rest =>
      let path := path ++ "." ++ f
      let member := (owner.bind fun s => i.directField? s.placeType? s.typeName f) <|>
        (owner.bind (·.placeType?)).bind (i.selectedField? · f) <|> i.packetLayout? owner f <|>
        (if receiver || !rest.isEmpty then owner.bind (·.layoutReceiver? f) else none) <|> visible path
      walk path member rest

def Index.lookup? (i : Index) (visible : SymbolLookup) (name : String) : Option Symbol :=
  i.dotted? visible name false

/-- Prefer an imported name. Otherwise use the selected receiver call
    from lowering, including during an edit of its arguments. -/
def Index.resolveCall? (i : Index) (callee : Token) (name : String) : Option Callee := do
  let p := i.doc.start callee
  guard (!i.numericType p callee name && !i.valueOperation callee name)
  if let some hit := i.authoredCall? p name then return hit
  let s ← i.methodSites[p]?
  guard (s.kind == .function && (i.doc.nameAt callee).1 == name)
  return {key := s.name,symbol := s,receiver := true}

/-- The Surface reader distinguishes a cut from an index. -/
private def Document.receiverSlice? (doc : Document) (row : Array Token) (j stop : Nat) : Option Surface.Expr := do
  let tokens := (row.extract j stop).push {row[stop]! with text := "<eof>"}
  let (e,c) ← ((Surface.expression 1).finish {path := doc.path,tokens}).toOption
  guard (c.pos == stop-j)
  return e

private def Document.receiver? (doc : Document) (dot : Position) : Option Surface.Expr := do
  let (j,stop) ← doc.receiverBounds? dot
  let row := doc.row (dot.line + 1)
  doc.receiverSlice? row j stop

private def Index.declared? (i : Index) (doc : Document) (names : SymbolLookup) : Surface.Expr → Option Core.Ty
  | .name t => do
    let s ← names t.text
    guard (s.kind == .variable)
    s.placeType? <|> i.calls.storageType? s.typeName
  | e@(.field base field) => do
    if let some ty := i.declared? doc names base then
      if let some s := i.typedField? ty field.text then return ← s.placeType?
    -- Group members are places indexed by their full source path.
    let (.name root,keys) := e.members Token.text | none
    let s ← names (".".intercalate (root.text :: keys))
    guard (s.kind == .variable)
    s.placeType?
  | .index base .. => do
    let ty := (← i.declared? doc names base).referent
    match ty with
    | .view _ elem | .slots elem | .cell elem => some elem
    | _ => ty.sliceElement? <|> Core.ExclusiveSlices.element? ty
  | .call t _ => do
    let site := t.selectorSite
    let member ← (doc.row site.line).find? (·.column == site.column)
    let callee ← i.resolveCall? member (doc.nameAt member).1
    let c ← callee.frame? i.calls
    let [result] := c.successResults | none
    guard c.typeParams.isEmpty
    i.calls.storageType? (← result.type)
  | _ => none

/-- A field declaration is visible at its own token. Look it up by
    name without adding every field to ordinary lexical searches. -/
private def Index.fieldSite? (i : Index) (doc : Document) (name : String) (p : Position) : Option Symbol :=
  i.fields.fold (fun found _ fields => found <|> (fields[name]?).filter fun s =>
    s.range.start == p && s.location.any (·.uri == doc.uri)) none

/-- A dotted suffix following a cut or call has an empty leading component.
    Supply its receiver only for this lookup, preserving lexical bindings. -/
def Index.memberScope (i : Index) (doc : Document) (names : SymbolLookup) (name : String) (start : Position) : SymbolLookup := Id.run do
  unless name.startsWith "." do
    return fun key => names key <|>
      if key == name && !name.contains '.' then i.fieldSite? doc key start else none
  let some e := doc.receiver? start | return names
  let declared := i.declared? doc names
  let view := Id.run (i.calls.byteReceiver? (fun v => pure (declared v)) e)
  let some ty := view.map Prod.snd <|> declared e | return names
  return fun key => names key <|>
    if key.isEmpty then some (Symbol.withPlace {name := "",kind := .variable} ty) else none

/-- Find the family of a single member or a member in a subset. -/
def Catalogs.memberOwner? (ts : Array Token) (k : Nat) : Option Nat := do
  guard (k ≥ 2)
  let prev := ts[k-1]!.text
  if prev == "::" then return k-2
  guard (prev == "[" || prev == ",")
  let pairs := Surface.Frame.Logical.Calls.through (k / 2) (fun j => ts[k-2*j-1]!.text == ",") 0
  let first := k - 2*pairs
  guard (first ≥ 3 && ts[first-1]!.text == "[" && ts[first-2]!.text == "::")
  return first-3

private def labelOffset (ts : Array Token) (t : Token) :=
  Analysis.partitionPoint ts fun u => u.line < t.line || u.line == t.line && u.endColumn ≤ t.column

def Catalogs.offset (codes : Catalogs) := labelOffset codes.tokens

def Catalogs.next (codes : Catalogs) (k : Nat) :=
  Surface.Frame.Logical.Calls.through codes.tokens.size (fun n => codes.tokens[n]!.text == ")") (k+1)

def Index.extentReceiver (i : Index) (k : Nat) (name : String) :=
  let row := i.codes.tokens
  let j := i.codes.next k
  row[j]?.any (·.text == ".") && row[j+1]?.any fun t =>
    t.unquoted.text == "len" && (!(i.globals[name ++ ".len"]?).any (·.kind == .function) || !i.doc.isCallee t)

private def afterMember (ts : Array Token) (k : Nat) :=
  k ≥ 4 && ts[k-1]!.text == "." && ts[k-3]!.text == "::"

def Index.catalogSymbol? (i : Index) (t : Token) (name : String) : Option Symbol := do
  let codes := i.codes
  guard (!codes.isEmpty)
  let p := i.doc.start t
  if let some (_,c) := codes.rows.getEntryGE? t.line then
    if c.family.range.start.line < t.line then
      if c.family.declaredAt i.doc p then return c.family
      if let some m := c.member? t.unquoted.text then
        if m.declaredAt i.doc p then return m
      if let some f := c.columns.get[t.unquoted.text]? then
        if f.declaredAt i.doc p then return f
      if i.templates.get.contains t.line then
        for (_,f) in c.columns.get do
          if f.declaredAt i.doc p then return f
        for (key,m) in c.labels.get do
          if m.line == t.line && m.column ≤ t.column && t.column < m.endColumn then return c.member key m
  let row := codes.tokens
  let k := codes.offset t
  let named := afterMember row k &&
    row[k-2]!.text != "*" && t.text != "mask" && !row[k+1]?.any (·.text == "(")
  let owner := if named then some (k-4) else Catalogs.memberOwner? row k
  let field := named || (owner.isSome && row[k+1]?.any (·.text == "["))
  let explicit := owner.isSome || row[k+1]?.any (·.text == "::")
  if !explicit && row[k+1]?.any (·.text == "[") then
    let c ← codes.tables[name]?
    guard (c.columns.get.isEmpty && !(i.lookup? (i.visible? p) name).any
      (fun s => s.kind == .variable || s.kind == .field))
    return {c.family with name}
  guard (explicit || i.extentReceiver k name)
  if explicit && i.templates.get.contains t.line then
    if owner.isNone && row[k+3]?.any (·.text == "[") then
      if let some s := i.localKind? .constant p name then return s
    let kind := if field then SymbolKind.property else if owner.isSome then .enumMember else .enum
    if let some s := i.localKind? kind p name then return s
  let n := owner.getD k
  let first := pathStart row n
  let root := row[first]!
  let name := if n == k && root.line == t.line then name else
    row.foldl (fun acc u => acc ++ u.unquoted.text) "" (start := first) (stop := n+1)
  let (root,name) ← if name.front != '.' then some (root,name) else do
    let j ← receiverStart? row first
    let verb := row[j]!.text
    let j := if Surface.Frame.Logical.Layout.Line.transfers.contains verb ||
        Surface.Frame.Logical.Layout.Line.controls.contains verb then j+1 else j
    let head ← (i.doc.receiverSlice? row j first).bind Surface.Frame.catalogName?
    pure (head,head.text ++ name)
  if explicit then
    if !named && row[n+3]?.any (·.text == "[") then
      if let some c := codes.tables[name]? then
        if let some f := c.columns.get[row[n+2]!.unquoted.text]? then
          return if owner.isSome then f else {c.family with name}
    let c ← codes.names[name]?
    if field then return ← c.columns.get[t.unquoted.text]?
    if owner.isSome then return ← c.member? t.unquoted.text
    return {c.family with name}
  -- A local field can share the name of an imported type and catalog.
  let p := i.doc.start root
  guard (!i.builtinSites.contains p)
  let key := root.unquoted.text
  let slot ← (i.visible? p key).filter (·.kind == .variable)
  i.lookup? (fun s => if s == key then some slot else none) name

/-- An explicit selection cannot fall back to a place, including the
    built-in count and member mask that have no declaration. -/
private def Index.catalogProperty (i : Index) (t : Token) : Bool :=
  let ts := if i.codes.tokens.isEmpty then i.doc.row t.line else i.codes.tokens
  let k := labelOffset ts t
  afterMember ts k || (k > 0 && ts[k-1]!.text == "::") || ts[k+1]?.any (·.text == "::")

def Index.referenceToken (i : Index) (t : Token) (key : String) :=
  nameToken t && !i.catalogProperty t && !i.valueOperation t key &&
    (t.text.front == '`' || !Surface.booleanWord key)

/-- An import or catalog selector names the provider even when a
    local type or place uses the same spelling. -/
def Index.namedSite? (i : Index) (t : Token) (name : String) (start : Position) : Option Binding :=
  i.modulePaths[start]? <|> do
    let symbol ← i.catalogSymbol? t name
    let start := if symbol.kind == .property then i.doc.start t else start
    return ⟨symbol,if symbol.declaredAt i.doc start then symbol.range else ⟨start,i.doc.stop t⟩⟩

def Index.resolveToken? (i : Index) (t : Token) (p : Position) : Option (Symbol × Range) := do
  let r := i.doc.span (t,t)
  if let some s := i.methodSites[r.start]? then return (s,r)
  let (name,start) := i.doc.nameAt t
  if let some site := i.namedSite? t name start then return (site.symbol,site.scope)
  guard (i.referenceToken t name)
  let scope := i.tokenScope p t name (i.visible? p)
  let s ← i.lookup? (i.memberScope i.doc scope name start) name
  return (s,⟨start,r.end⟩)

def Index.resolve? (i : Index) (p : Position) : Option (Symbol × Range) := do
  let t ← (i.doc.row (p.line+1)).find? fun t => contains (i.doc.span (t,t)) p
  i.resolveToken? t p

/-- A declaration can be visible under several names, even in one file.
    Collect candidate words, then disambiguate each use in its own scope. -/
def Index.references (i : Index) (target : Symbol) (definition : Location) : Array Location := Id.run do
  -- Several generated procedures can share one source range.
  let same := fun (s : Symbol) => s.target == target.target && s.location == some definition &&
    s.worker? == target.worker? && (s.callee?.isNone || target.callee?.isNone || s.callee? == target.callee?)
  let key := Identifier.short (if target.kind == .variable then target.target else target.name)
  let mut names := Std.HashSet.ofList [key]
  let mut scopes : List Binding := [⟨target,i.doc.fileScope⟩]
  if target.kind == .variable then
    -- Places and their argument labels have the same binding name.
    let bindings := i.locals.getD target.target []
    scopes := (bindings.filter fun b => same b.symbol).mergeSort (fun a b => a.scope.start ≤ b.scope.start)
  else
    for (n,s) in i.globals do
      if same s then names := names.insert (Identifier.short n)
    if target.kind == .function then
      for (_,family) in i.families do
        for (name,s) in family do
          if same s then names := names.insert (Identifier.short name)
      for (p,s) in i.methodSites do
        unless same s do continue
        if let some t := (i.doc.row (p.line + 1)).find? (fun t => i.doc.start t == p) then
          names := names.insert (Identifier.short t.unquoted.text)
    if target.kind == .enum || target.kind == .constant then
      let providers := if target.kind == .enum then i.codes.names else i.codes.tables
      for (alias,c) in providers do
        if same c.family then names := names.insert (Identifier.short alias)
    if target.kind == .module then
      for (_,site) in i.modulePaths do
        if same site.symbol then names := names.insert site.symbol.name
    for (name,bs) in i.locals do
      for b in bs do
        if same b.symbol then
          names := names.insert (Identifier.short name)
          break
  let mut occurrences : Std.HashMap Position Range := {}
  for (word,b) in i.computed.getD target.target [] do
    if same b.symbol then
      names := names.insert word.unquoted.text
      occurrences := occurrences.insert (i.doc.start word) b.scope
  let aliases := names.size > 1
  let mut found := #[]
  -- Visit overlapping bindings in source order without repeating a token.
  let mut visited : Position := ⟨0,0⟩
  for b in scopes do
    let scope := b.scope
    let start := if scope.start < visited then visited else scope.start
    if scope.end ≤ start then continue
    visited := scope.end
    -- An argument label already identifies exactly one checked occurrence.
    if b.symbol.callee?.isSome then
      found := found.push ⟨i.doc.uri,scope⟩
      continue
    for row in i.doc.rows[start.line:scope.end.line+1] do
      for t in row do
        let word := if t.text.front == '`' then Identifier.short t.unquoted.text else t.text
        unless (if aliases then names.contains word else key == word) do continue
        let p := i.doc.start t
        unless start ≤ p && p < scope.end do continue
        let hit := if occurrences.isEmpty then none else (occurrences[p]?).map (target,·)
        let some (s,r) := hit <|> i.resolveToken? t p | continue
        if target.kind == .module && p != r.start then continue
        let loc : Location := ⟨i.doc.uri,r⟩
        if same s && loc != definition then found := found.push loc
  return found

private def completionKind : SymbolKind → Nat
  | .function => 3 | .module => 9 | .field => 5 | .struct => 22 | .enum => 13
  | .enumMember => 20 | .typeParameter => 25 | .constant => 21 | _ => 6

/-- The declaration stores a field's generic type. Follow the receiver's
    actual arguments to recover the type of a nested place. -/
private def Index.projectedType? (i : Index) (names : SymbolLookup) (owner : String) : Option Core.Ty := do
  let base :: field :: rest := owner.splitOn "." | none
  let ty ← (← names base).placeType?
  let scope := i.properties
  let (_,ty) ← (Core.FieldProjection.resolve scope.records ⟨scope.origin,some scope.origin⟩ ty (field::rest)).toOption
  return ty

private def Document.completionSpan (doc : Document) (p : Position) : String × Range × (String → Symbol → String) := Id.run do
  let row := doc.row (p.line+1)
  let pos := Document.offset doc.map p
  let point := doc.map.site pos
  -- Recover the prefix inside an unfinished backtick for this edit only.
  let recover := row.isEmpty
  let row := if recover then
      let text := doc.map.source.extract ⟨(doc.map.origin p.line).byte⟩ pos
      let read := fun s => (Surface.lex doc.path s point.line).toOption
      ((read text <|> read (text ++ "`")).getD #[]).pop
    else row
  let word := row.find? fun t => t.column ≤ point.column && point.column ≤ t.endColumn && nameToken t
  let t := word.getD (point.token "")
  let quoted := t.text.front == '`'
  let part := t.unquoted.text.take (point.column - t.column - if quoted then 1 else 0)
  let (key,start) := doc.nameAt t part row
  -- Keep the authored qualifier, including any intervening comments.
  let head := doc.map.source.extract (Document.offset doc.map start) (Document.offset doc.map (doc.start t))
  let skip := key.length - part.length
  let render := fun (name : String) (s : Symbol) =>
    let worker := s.kind == .function
    let text := if worker && Core.primitiveConversion name then s.target else name
    let suffix := text.drop skip
    let spelling := if worker then Surface.Driver.quotedWorker? text true (Source.LayoutQuery.fromCall? name).isSome else none
    if let some full := spelling then
      if skip == 0 then full else head ++ (Surface.Driver.quotedWorker? suffix true true).getD suffix
    else head ++ (if quoted then "`" ++ suffix ++ "`" else Surface.spellTarget suffix)
  return (key,⟨start,if recover then p else doc.stop t⟩,render)

def Index.complete (i : Index) (p : Position) (previous : Option Index) : Json := Id.run do
  let (stem,r,render) := i.doc.completionSpan p
  let current := i.scope r.start
  -- A partial edit can stop parsing before declarations are produced.
  -- Reuse the last successful names for suggestions only.
  let previous := previous.filter fun _ => i.error.isSome
  let mut names := previous.elim current fun old => (old.scope p).insertMany current
  if let some (owner,_) := Identifier.qualified stem then
    let active := previous.getD i
    let lookup := active.memberScope i.doc (names[·]?) stem r.start
    let receiver := i.dotted? lookup owner true <|> previous.bind (·.dotted? lookup owner true)
    let ty? := receiver.bind (·.placeType?) <|> active.projectedType? lookup owner
    if let some ty := ty? then
      for name in active.properties.names ty do
        let member := {name,kind := .field,presentation := .pure {detail := name ++ ": word"} : Symbol}
        names := names.insert (owner ++ "." ++ name) member
      let (base,stored) := match ty.referent with
        | .cell elem => (recordName elem,(active.fields.getD (recordName elem) {}).keys)
        | _ => (recordName ty,[])
      if let some row := active.shapes.lookup? base then
        for key in stored ++ row.selectors.ordered.map Prod.fst do
          if let some field := active.selectedField? ty key then
            names := names.insert (owner ++ "." ++ key) field
    let keys := (ty?.map recordName <|> receiver.map (·.typeName)).toList
    for key in (if ty?.any packetView then "bytes" :: keys else keys) do
      let fields := i.fields[key]? <|> previous.bind (·.fields[key]?)
      if let some fields := fields then
        let view := active.memberView ty?
        for (name,f) in fields do
          if visibleMember key ty? name then names := names.insert (owner ++ "." ++ name) (view f)
  let candidates := names.toList.filter fun (n,_) => n.startsWith stem
  return toJson <| (candidates.mergeSort (fun a b => a.1 < b.1)).map fun (name,s) =>
    Json.mkObj [("label",toJson name),("detail",toJson s.detail),("kind",toJson (completionKind s.kind)),
      ("textEdit",toJson ({range := r,newText := render name s} : Lean.Lsp.TextEdit))]

def Index.outline (i : Index) : Json :=
  let own := (i.hiddenTypes.toList ++ i.globals.toList).filterMap fun (name,s) =>
    if s.target == name && s.location.any (·.uri == i.doc.uri) then some s else none
  toJson <| (own.mergeSort (fun a b => a.range.start < b.range.start)).map fun s =>
    Lean.Lsp.DocumentSymbol.mk {
      name := s.target,detail? := some s.detail,kind := s.kind
      range := s.range,selectionRange := s.location.get!.range}

end Vive.Editor
