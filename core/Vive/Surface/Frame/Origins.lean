-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Replacement
import Vive.Source.Syntax
import Vive.Surface.Frame.SourcePositions
import Vive.Surface.Frame.LocatedMessage
import Vive.Surface.Frame.Family.Cells
import Vive.Surface.Frame.Qualifier

namespace Vive.Surface.Frame

/-- A module loop can invoke the same written line several times.
    Its output position distinguishes the copies at that line. -/
structure FamilyInstance where
  line : Nat
  start : Nat := 0
  deriving DecidableEq, Hashable, Repr

/-- Tokens of one argument can come from different invocations.
    Retain each supplier's declarations and captured roles. -/
structure ModuleOrigin (roles : Type) where
  file : String
  instance? : Option FamilyInstance := none
  roles? : Option roles := none

/-- Keep the author's scope and offset within a substituted operand
    until the worker's signature determines whether this name binds. -/
structure WorkerSource where
  key : String
  offset : Nat
  file? : Option String
  instance? : Option FamilyInstance
  statement? : Option (String × Nat)
  width : Nat
  alias? : Option String := none

/-- A selected operand predates a body. An explicit supply inside
    that body can name a declaration through this particular input. -/
inductive OperandUse where
  | selected (slot? : Option String)
  | supplied (slot : String)
  | assembly
  | malformed (column : Nat)
  deriving DecidableEq

structure SuppliedInput (roles : Type) where
  text : String
  marks : LocalMarks
  key : String
  owner? : Nat → Option (ModuleOrigin roles)
  holes : LocalMarks
  workers : List WorkerSource := []
  parameters : List (Nat × List ((String × Nat) × OperandUse)) := []

abbrev Substitution.Bindings := Std.HashMap String String

structure InputBindings (roles : Type) where
  definition : String × Nat
  address? : Option String
  find? : String → Option (SuppliedInput roles)
  caller : Substitution.Bindings
  parameter : Bool

inductive RoleScope where
  | statement (inputs : InputBindings RoleScope)
  | declaration (find? : String → Option (SuppliedInput RoleScope))

abbrev ModuleSite := ModuleOrigin RoleScope
abbrev StatementInputs := InputBindings RoleScope
abbrev StatementInput := SuppliedInput RoleScope

@[inline] def ModuleOrigin.inputs? (s : ModuleSite) : Option StatementInputs :=
  if let some (.statement inputs) := s.roles? then some inputs else none

def RoleScope.find? : RoleScope → String → Option StatementInput
  | .statement inputs => inputs.find?
  | .declaration find? => find?

def SuppliedInput.supplier? (arg : StatementInput) :=
  ((arg.owner? 0).bind (·.inputs?)).map (·.definition)

/-- A forwarded expression carries its marks and lexical origins.
    A fresh local can also appear in a typed declaration. -/
structure LocalKey where
  marks : LocalMarks := []
  declared : Bool := false
  /-- Whole braced selections copied through operands and defaults. -/
  holes : LocalMarks := []
  /-- Supplied tokens written in an intermediate provider. Unlisted
      token starts refer to the instantiating module. -/
  modules : List (Nat × ModuleSite) := []
  workers : List (Nat × List WorkerSource) := []
  /-- Preserve the roles of individual components across applications. -/
  parameters : List (Nat × List ((String × Nat) × OperandUse)) := []

private def within (start width : Nat) (items : List (Nat × α)) :=
  items.filterMap fun (i,x) => if start ≤ i && i < start+width then some (i-start,x) else none

def LocalKey.slice (key : LocalKey) (start width : Nat) : LocalKey :=
  {marks := within start width key.marks, holes := within start width key.holes
   modules := within start width key.modules, workers := within start width key.workers,
   parameters := within start width key.parameters}

abbrev LocalKeys := Std.HashMap String LocalKey

/-- A wrapped occurrence keeps its exact key. A hole can also name a protected input. -/
def LocalKeys.find? (keys : LocalKeys) (key : String) : Option LocalKey :=
  keys[key]? <|> do
    guard (key.length ≥ 2 && ((key.front == '{' && key.back == '}') ||
                              (key.front == '`' && key.back == '`')))
    let name := Identifier.inside key
    if key.front == '{' then Family.explicit? keys name else keys[name]?

structure LocalRow where
  source : String
  keys : LocalKeys
  /-- Substitutions already made before projecting a fragment's rows. -/
  inputs : List Replacement := []
  /-- Worker-bound occurrences in the fragment’s own spelling. -/
  workerInputs : List Nat := []
  /-- Occurrences that may be roles of a selected worker contract. -/
  pending : List Nat := []
  positions : SourcePositions source := SourcePositions.build source

/-- The start of a physical row in the appended invocation text. -/
structure ArgumentSite where
  offset : Nat
  number : Nat
  changes : List Replacement

structure ArgumentRows where
  scope : LocalRow
  /-- Number of edits that precede the join in the invocation row. -/
  prior : Nat
  sites : List ArgumentSite

def ArgumentRows.locate? (args : ArgumentRows) (offset : Nat) : Option (Nat × Nat) := do
  let row ← args.sites.find? (·.offset ≤ offset)
  let original := row.changes.foldl (fun col edit => edit.original col) (offset-row.offset)
  return (row.number,original+1)

structure ByteOperand where
  token : String
  family : String
  owner? : Option ModuleSite

structure ColumnOrigins where
  numbers : Array (Option ModuleSite) := #[]
  pieces : Array ByteOperand := #[]

inductive RowRole where
  | source
  | head (label? : Option Nat)
  | operand (qualifier : Substitution.Qualifier) (label? : Option Nat)
  | joined (args : ArgumentRows)
  /-- Catalog operands keep their suppliers when projection rewrites a row. -/
  | columns (owners : Thunk ColumnOrigins)
  | default
  | annotation
  deriving Inhabited

/-- Both read earlier inputs before the body introduces new bindings. -/
def RowRole.isParameter (role : RowRole) := role matches .default | .annotation

def RowRole.isHead (role : RowRole) := role matches .head _

def RowRole.isOperand (role : RowRole) := role matches .operand ..

def RowRole.qualifier : RowRole → Substitution.Qualifier
  | .operand q _ => q
  | _ => .bare

/-- The byte distance from a trailing name to the end of its authored
    row is unchanged by adjusting the indentation. -/
def RowRole.label? : RowRole → Option Nat
  | .head n | .operand _ n => n
  | _ => none

def RowRole.arguments? : RowRole → Option ArgumentRows
  | .joined args => some args
  | _ => none

/-- Authored lines that set omitted types or edit permissions. -/
abbrev RoleDirectives := Array (Nat × String)

/-- An instantiation starts with the settings at its definition.
    Only expansion can close a declaration group. -/
inductive GroupBoundary where
  | ordinary
  | family (arithmetic : Source.ArithmeticMode) (definition : String × Nat) (roles : RoleDirectives)
  | dedent
  | fragment (root : Nat) (calls : List ((String × Nat) × Nat))
  deriving Inhabited

def GroupBoundary.closes (g : GroupBoundary) := g matches .dedent

def GroupBoundary.mode (g : GroupBoundary) (outer : Source.ArithmeticMode) :=
  match g with
  | .family arithmetic .. => arithmetic
  | _ => outer

/-- The template owning a generated row. Replaying replacements in
    reverse order recovers the authored column of each token. -/
structure RowOrigin where
  number : Nat
  boundary : GroupBoundary := .ordinary
  file : Option String := none
  instance? : Option FamilyInstance := none
  statement? : Option (String × Nat) := none
  changes : List Replacement := []
  fragment : Option LocalRow := none
  role : RowRole := .source
  caller : Substitution.Bindings := {}
  privateRoots : PrivateRoots := .pure {}
  /-- Delayed diagnostics keyed by the bound occurrence. Keep them separate
      from the lexical ownership and column map of the emitted row. -/
  joins? : Option LocalKeys := none
  cache : Replacement.Cache changes := none
  deriving Inhabited

@[inline] abbrev RowOrigin.withChanges (o : RowOrigin) (edits : List Replacement) :=
  {o with changes := edits, cache := Replacement.cached edits}

def GroupBoundary.at (sites : Array RowOrigin) (line : Nat) :=
  (sites[line-1]?.map (·.boundary)).getD .ordinary

def RowOrigin.atCall (o : RowOrigin) :=
  match o.role.arguments? with
  | none => o
  | some more => {o with fragment := some more.scope}

def RowOrigin.column (origin : RowOrigin) (col : Nat) :=
  origin.changes.foldl (fun offset edit => edit.original offset) (col - 1) + 1

@[inline] private def indexedColumn (origin : RowOrigin) (col : Nat) :=
  Replacement.position origin.changes origin.cache (col-1) + 1

@[csimp] private theorem column_eq : RowOrigin.column = indexedColumn := rfl

@[inline] abbrev RowOrigin.lookup (o : RowOrigin) (off : Nat)
    (literal : α) (inserted : Nat → Nat → Nat → α) :=
  Replacement.read o.changes o.cache off literal inserted

/-- Removing the indentation leaves the UTF-8 suffix unchanged.
    Count characters on the full row to recover the column. -/
def LocalRow.supplied (row : LocalRow) (remaining : Nat) :=
  !row.inputs.isEmpty &&
    Replacement.supplied row.inputs (row.source.extract 0 ⟨row.source.utf8ByteSize - remaining⟩).length

/-- A private root may have a literal or supplied suffix. -/
@[inline] def LocalMark.word? (m : LocalMark) (value : String) :=
  if m.width == value.length then m.spelling?
  else m.spelling?.map (· ++ value.drop m.width)

def LocalRow.exactInput (row : LocalRow) (name : String) :=
  (row.keys["{" ++ name ++ "}"]?).any (!·.declared)

/-- A quoted use keeps its spelling. A hole keeps the declared mark
    if the fragment has an exact input for that marked role. -/
def LocalMark.atKey (m : LocalMark) (key : String) (scope? : Option LocalRow := none) :=
  if key.front == '`' then {m with spelling? := some key} else
  if Family.inBraces key && m.spelling?.any (fun name =>
      !scope?.any (·.exactInput name)) then
    {m with spelling? := some (Family.unbraced key)}
  else m

/-- Locate all roles of an inserted token with one replay of the row. -/
inductive TokenOrigin where
  | literal
  | caller
  | bound (name : String) (key? : Option LocalKey) (offset : Nat)

def TokenOrigin.locate (scope : Option LocalRow) (changes : List Replacement) (off : Nat)
    (cache : Replacement.Cache changes := none) : TokenOrigin :=
  Replacement.read changes cache off .literal fun first width offset =>
    match scope with
    | none => .caller
    | some r =>
      let name := sourceSlice r.source first width r.positions
      .bound name (r.keys.find? name) offset

/-- An unfilled hole can temporarily select a protected input before a
    row supplies the binder's keywords. Record the site before forwarding
    it through a helper whose own inputs can have the same spelling. -/
def RowOrigin.deferMark (row : RowOrigin) (hole : String) (m : LocalMark) :=
  if let some plan := row.privateRoots.selected? then
    if m.pending?.isNone && m.spelling?.isSome && Family.inBraces hole &&
        !row.caller.contains (Family.unbraced hole) then
      {m with pending? := some (.delayed plan.address (Family.unbraced hole))}
    else m
  else m

def TokenOrigin.mark? (row : RowOrigin) : TokenOrigin → Option LocalMark
  | .bound name entry offset => entry.bind fun key =>
    (key.marks.lookup offset).map fun m => if key.declared then row.deferMark name (m.atKey name row.fragment) else m
  | _ => none

@[inline] def TokenOrigin.owner? (origin : TokenOrigin) (literal : Option ModuleSite) : Option ModuleSite :=
  match origin with
  | .literal => literal
  | .caller => none
  | .bound _ entry offset => entry.bind fun key => if key.declared then literal else key.modules.lookup offset

@[inline] def RowOrigin.token (row : RowOrigin) (column : Nat) :=
  TokenOrigin.locate row.fragment row.changes (column-1) row.cache

def RowOrigin.mark? (row : RowOrigin) (column : Nat) :=
  (row.token column).mark? row

/-- A marker supplies one complete operand. Its tokens can also
    carry a role from an enclosing worker with a different signature. -/
def LocalKey.offer (k : LocalKey) (role : WorkerSource) :=
  let start := role :: (k.workers.lookup 0).getD []
  let rest := k.workers.filterMap fun (i,rs) =>
    if i == 0 then none else some (i,{role with offset := i}::rs)
  {k with workers := (0,start) :: rest}

def LocalKey.workerRefs (k : LocalKey) (offset : Nat) :=
  match k.workers.lookup offset with
  | some rs => rs
  | none => ((k.workers.lookup 0).getD []).filterMap fun (ref : WorkerSource) =>
    if ref.offset == 0 && offset < ref.width then some {ref with offset} else none

/-- A forwarded worker grant must cover the complete operand. -/
def LocalKey.wholeWorkers (k : LocalKey) (text : String) :=
  ((k.workers.lookup 0).getD []).filter fun (ref : WorkerSource) => ref.offset == 0 && ref.width == text.length

/-- A copied range can rebind a bare syntax input in the issuing
    statement. A protected input already names its whole slot. -/
private def LocalKey.forwarded (role : LocalKey) (key : String) (site? : Option (String × Nat)) :=
  site?.elim role.parameters fun site =>
    if role.declared || key.front == '{' then role.parameters else
      let uses := (site,OperandUse.supplied key) :: (role.parameters.lookup 0).getD []
      (0,uses) :: role.parameters.filter (·.1 != 0)

def RowOrigin.input? (o : RowOrigin) (key : String) : Option StatementInput := do
  let text ← o.caller[key]?
  let role := (o.fragment.bind (·.keys[key]?)).getD {}
  -- A private binding can supply a name in a type as well as a place.
  -- Keep its lexical module when a copied range selects that binding.
  let modules := if role.declared then
      match o.file with
      | some file => [(0,({file,instance? := o.instance?} : ModuleSite))]
      | none => []
    else role.modules
  return ⟨text,role.marks.reverse,key,modules.lookup,role.holes,role.wholeWorkers text,role.forwarded key o.statement?⟩

/-- Selector cells and interpolations in a larger operand have already
    been supplied. A whole syntax name can still be a binder. -/
@[inline] def selectedPart (mark : Option LocalMark) (i : Nat) (arg : String) :=
  if i == 0 then
    arg.front == '{' && !Family.bracedName arg ||
      mark.any (fun m => m.pending?.isSome && m.width < arg.length)
  else arg.front == '[' || mark.any (·.pending?.isSome) || (arg.toSubstring.drop i).front == '{'

/-- Declaring the bare local can mark its braced alias as declared too.
    That alias still identifies its own supplied column. -/
@[inline] def LocalKey.suppliesName (entry : LocalKey) (name : String) :=
  !entry.declared || Family.inBraces name

@[inline] private def RowOrigin.argument? (row : RowOrigin) (name : String) :=
  row.caller[name]? <|> Family.explicit? row.caller (Family.unbraced name)

/-- Dots and subscripts continue a path. A separating operator or
    closing delimiter ends it before the fragment's suffix. -/
private def reachesSuffix (s : String) (pos : Nat) (depth := 0) : Except String Bool :=
  if live : pos < s.utf8ByteSize then
    Lexer.scanStep s "" pos 1 1 live fun i _ _ word =>
      match word.getD "" with
      | "(" | "[" | "{" => reachesSuffix s i.val (depth+1)
      | ")" | "]" | "}" => if depth == 0 then .ok false else reachesSuffix s i.val (depth-1)
      | w =>
        if depth == 0 && (Parser.power w > 0 || w == "," || w == ".." || w == "..=") then .ok false
        else reachesSuffix s i.val depth
  else .ok true
termination_by s.utf8ByteSize - pos
decreasing_by all_goals have := i.property; omega

/-- A suffix can extend the last component of a supplied path. Check
    the authored boundary before quotes or static selections split it. -/
private def TokenOrigin.extended? (source : TokenOrigin) (row : RowOrigin) (column : Nat) :
    Option (String × Nat) := do
  let .bound key _ offset := source | none
  let owner ← row.statement?
  guard (!key.isEmpty)
  let fragment ← row.fragment
  let start := row.column column - 1
  let joins := fun (c brace : Char) => c == brace || c == '`' || Template.nameChar c
  let written := fun (i : Nat) (brace : Char) =>
    let rest := fragment.positions.suffix i
    !rest.isEmpty && joins rest.front brace
  let before := offset == 0 && start > 0 && written (start-1) '}'
  let after := written (start+key.length) '{'
  guard (before || after)
  let some arg := row.argument? key | return owner
  -- Adjacent markers can supply a dot, subscript or operator between names.
  let neighbor := fun (col : Nat) (brace : Char) =>
    match row.token col with
    | .bound k _ i => (row.argument? k).all fun text => joins (text.toSubstring.drop i).front brace
    | _ => true
  if before && joins arg.front '{' && neighbor (column-1) '}' then return owner
  guard (after && joins arg.back '}' && neighbor (column+arg.length-offset) '{')
  let tail := arg.toSubstring.drop offset
  guard (tail.all Template.nameChar || !(reachesSuffix arg tail.startPos.byteIdx matches .ok false))
  return owner

def RowOrigin.selected (row : RowOrigin) (name : String) (entry : Option LocalKey) (i : Nat) :=
  row.role.isParameter ||
    (row.argument? name).any fun arg =>
      selectedPart (entry.bind (·.holes.lookup i)) i arg ||
        i == 0 && (entry.bind (·.marks.lookup 0)).any (·.width < arg.length)

/-- An input can forward a pending check to another template. -/
@[inline] def RowOrigin.joinNotes (row : RowOrigin) (key : String) (i : Nat) :=
  (row.joins?.bind fun keys => (keys.find? key).bind (·.parameters.lookup i)).getD []

def TokenOrigin.uses (source : TokenOrigin) (row : RowOrigin) :
    List ((String × Nat) × OperandUse) := Id.run do
  let .bound name entry i := source | return []
  let inherited := row.joinNotes name i ++ (entry.bind (·.parameters.lookup i)).getD []
  let some site := row.statement? | return inherited
  -- A part may already be selected when the complete name supplies
  -- a new binder. A parameter was read before the receiving body.
  let issued := if i == 0 && entry.any (·.suppliesName name) then
      (site,OperandUse.supplied name)::inherited else inherited
  if row.selected name entry i then
    let key? := if name.front == '{' || (i == 0 && row.role.isParameter && row.fragment.any (·.source == name))
      then some name else none
    return (site,.selected key?)::(if row.role.isParameter then inherited else issued)
  return issued

/-- Carry the fragment that extended a name through defaults and relays. -/
def TokenOrigin.operandUses (source : TokenOrigin) (row : RowOrigin) (column : Nat) :=
  let scopes := source.uses row
  match source.extended? row column with
  | some issuer => (issuer,OperandUse.assembly) :: scopes
  | none => scopes

def TokenOrigin.parameters (source : TokenOrigin) (row : RowOrigin) :=
  (source.uses row).filterMap fun
    | (site,.selected key?) => some (site,key?)
    | _ => none

/-- Follow whole aliases up to an earlier selection in the same
    statement. Selections supplied by other statements remain in scope. -/
def TokenOrigin.supplies (source : TokenOrigin) (row : RowOrigin) :=
  (source.uses row).foldr (init:=[]) fun (site,use) acc =>
    match use with
    | .assembly | .malformed _ => acc
    | .supplied key => (site,key) :: acc
    | .selected key? => match key?.filter (·.front != '{') with
      | some key => (site,key) :: acc
      | none => acc.dropWhile (·.1 == site)

def TokenOrigin.workers (source : TokenOrigin) (row : RowOrigin) (column : Nat) : List WorkerSource := Id.run do
  let .bound key carrier offset := source | return []
  let supplied := carrier.elim [] (·.workerRefs offset)
  if let some origin := row.fragment then
    unless origin.pending.isEmpty do
      let start := row.column (column-offset)
      let distance := (origin.positions.suffix (start-1)).bsize
      if origin.pending.contains distance then
        let width := (row.caller[key]?).elim 0 String.length
        -- A typed place uses the public label. A separately supplied
        -- syntax input leaves the protected column independent.
        let key := if carrier.any (·.declared) then
            let name := Surface.spellName (Source.memberName key)
            if !row.caller.contains name || origin.keys[name]?.any (·.declared) then name else key
          else key
        return ⟨key,offset,row.file,row.instance?,row.statement?,width,none⟩ :: supplied
  return supplied

def LocalRow.copiedHole? (scope : LocalRow) (name : String) (offset : Nat) :=
  (scope.keys.find? name).bind (·.holes.lookup offset)

/-- A default can copy a supplied name whole or into a list. Its
    braces interpolate the input, without changing its binding. -/
def LocalRow.copiesInput (origin : LocalRow) (row : RowOrigin) :=
  row.role matches .default && (origin.source.front == '[' || Family.bracedName origin.source)

/-- A quoted input accepts two spellings. Keep the one the caller used. -/
def RowOrigin.quotedInput (row : RowOrigin) (key : String) :=
  let role := "`" ++ Family.roleKey key ++ "`"
  row.fragment.any (fun r => r.keys[role]?.any (!·.declared))

/-- Follow explicit applications of a syntax input through helpers. -/
def TokenOrigin.passed (source : TokenOrigin) (row : RowOrigin) (m : LocalMark) : LocalMark := Id.run do
  let .bound key (some e) 0 := source | return m
  let some site := row.statement? | return m
  if e.declared || !Family.inBraces key && m.pending?.isNone then return m
  if row.selected key (some e) 0 then
    -- A selection copied without a new spelling retains its original supplier.
    if m.spelling?.isNone then return m
    -- A parameter reads the same earlier inputs as a body expression.
    if row.role.isParameter && !row.fragment.any (·.copiesInput row) then
      if let some (.syntaxInput id) := m.pending? then
        let uses := source.supplies row
        if !uses.isEmpty then return {m with pending? := some (.via (some id) uses)}
      -- An open operand keeps its earlier suppliers. A bare input
      -- alone cannot authorize its separately protected column.
      if m.pending?.isNone && (row.argument? key).any (·.front == '{') then
        let uses := source.supplies row
        let issuer? := if uses.any (·.2.front != '{') then some site else none
        return {m with pending? := some (.via issuer? uses)}
    if m.pending?.isNone && ((e.modules.lookup 0).bind (·.inputs?)).isNone then
      return {m with pending? := some (.via (some site) [])}
    return m
  let r := (site,key)
  match m.pending? with
  | some (.delayed ..) => return m
  | some (.syntaxInput id) => return {m with pending? := some (.via (some id) (source.supplies row))}
  | some (.via id uses) => return {m with pending? := some (.via id (r::uses))}
  | none =>
    -- Retain each supplying slot so either a later declaration or
    -- an exact protected spelling can resolve the open name.
    return {m with pending? := some (.via none (source.supplies row))}

def TokenOrigin.receivers (source : TokenOrigin) : List ((String × Nat) × String) := Id.run do
  let .bound _ (some e) offset := source | return []
  let some (.via _ uses) := (e.holes.lookup offset).bind (·.pending?) | return []
  return uses

/-- An exact syntax formal consumes its braces. A private capture
    keeps its own address, and a plain input can supply the inner name. -/
def LocalRow.holeInput? (origin : LocalRow) (caller : Substitution.Bindings) (hole : String) : Option String :=
  match origin.keys[hole]? with
  | none =>
    let key := Family.unbraced hole
    if caller.contains hole || (Family.explicit? origin.keys key).any (fun e => !e.declared && !e.marks.isEmpty) then none else some key
  | some entry => if entry.declared then some hole else none

/-- The template can bind its own marked column. Elsewhere a
    supplied input still names the column its author selected. -/
def LocalRow.argumentScope (origin : LocalRow) (row : RowOrigin) (key name : String) :=
  if name.front == '{' then none else do
    let definition ← row.statement?
    let entry ← Family.explicit? origin.keys key
    guard (!entry.declared)
    return MarkScope.syntaxInput definition

/-- Keep the origin of each hole when a caller supplies its name.
    An exact syntax key consumes the braces. Its mark still identifies
    the supplied member inside a larger operand. -/
@[inline] def TokenOrigin.hole? (row : RowOrigin) (origin : LocalRow) (text : Substring)
    (source : TokenOrigin) : Option LocalMark := do
  let .bound hole entry offset := source | none
  let carried := entry.bind (·.holes.lookup offset)
  let fresh := carried.any fun m =>
    offset == 0 && Family.inBraces hole && (row.argument? hole).any fun name =>
      if name.length != m.width then false
      else if name.front != '`' then
        -- After an exact input consumes its braces, a new interpolation
        -- can name an open hole or an operand in a parameter expression.
        m.spelling?.isNone &&
          (entry.any (·.declared) || !origin.keys.contains hole) &&
          (Family.bracedName name || row.quotedInput hole ||
            row.role.isParameter && !origin.copiesInput row &&
              !(source.supplies row).any (fun (_,key) => key.startsWith "{`" && Family.roleKey key == name))
      else
        -- A relay supplies the same literal as a direct call. Keep the
        -- mark if it identifies a parameter read here or an earlier slot.
        let owner? := row.statement?
        let read := (entry.bind (·.parameters.lookup 0)).any fun prior =>
          prior.any (fun (site,use) => owner?.any (· == site) && use matches .selected ..)
        !read && !row.quotedInput hole && !Family.earlierOperand name owner? (source.supplies row)
  if let some m := carried.filter (fun _ => !fresh) then return m
  guard (offset == 0 && Family.inBraces hole)
  let key := Family.unbraced hole
  let input := origin.holeInput? row.caller hole
  let name ← Family.explicit? row.caller (input.getD (if row.caller.contains hole then hole else key))
  -- A whole-name mark over a literal prefix would hide the input's interior marks.
  guard (if text == "{".toSubstring then Family.bracedName name else
    (fresh || entry.elim true (·.holes.isEmpty)) && text.take name.length == name.toSubstring &&
      (Family.inputName name || (row.privateRoots.selected?.isSome && name.front.isDigit)))
  let pending? := input.bind fun k => origin.argumentScope row k name
  let spelling? := if pending?.isSome && origin.copiesInput row then none else input.map fun _ => key
  return row.deferMark hole {pending?, width := name.length, spelling?}

@[inline] def holeStart (text : String) (byte := 0) :=
  let first := Lexer.byteAt text byte
  Lexer.letter first || first == Lexer.ascii '`' || first == Lexer.ascii '{'

@[inline] def RowOrigin.holeAt? (row : RowOrigin) (text : Substring) (read : Unit → TokenOrigin) : Option LocalMark := do
  let origin ← row.fragment
  guard (holeStart text.str text.startPos.byteIdx || Lexer.digit (Lexer.byteAt text.str text.startPos.byteIdx))
  let source := read ()
  (source.hole? row origin text).map (source.passed row)

def RowOrigin.suppliedHole? (row : RowOrigin) (column : Nat) (text : Substring) :=
  row.holeAt? text fun _ => row.token column


/-- Keys record forwarded holes in reverse order. Visit only the
    boundaries visible inside this token, in spelling order. -/
private def TokenOrigin.offsets (source : TokenOrigin) (inputs : Bool) (start width : Nat) (out : List Nat) :=
  let tail := match source with
    | .bound _ (some key) off =>
      let push := fun tail i => if off < i && i < off+width then (start+(i-off)) :: tail else tail
      if inputs then key.parameters.foldl (fun tail x => push tail x.1) out
      else key.holes.foldl (fun tail x => push tail x.1) out
    | _ => out
  if start == 0 then tail else start :: tail

/-- Each earlier edit ends by the right edge of the next edit's
    original span. Compare endpoints in their shared coordinates. -/
private def endsBefore (limit : Nat) : List Replacement → Bool
  | [] => true
  | e::rest => e.start+e.inserted ≤ limit && endsBefore (e.start+e.removed) rest

/-- Replay the interval [off,limit) starting at `start` in the final
    spelling. An earlier edit can affect either side of an insertion. -/
private def RowOrigin.offsets (row : RowOrigin) (source : TokenOrigin) (inputs : Bool) (column : Nat)
    (edits : List Replacement) (off start limit : Nat) (out : List Nat) (ordered := false) : List Nat :=
  match edits with
  | [] => out
  | e :: rest =>
    if limit <= e.start then row.offsets source inputs column rest off start limit out ordered else
    let stop := e.start+e.inserted
    if stop <= off then
      row.offsets source inputs column rest (off-e.inserted+e.removed) start (limit-e.inserted+e.removed) out ordered
    else
      let lo := e.start-off
      let hi := min limit stop - off
      -- A split needs no suffix walk if the remaining edits all
      -- end to its left. Smaller prefixes inherit that ordering.
      let ordered := ordered || (stop < limit && endsBefore (e.start+e.removed) rest)
      let out := if stop < limit && !ordered then
        row.offsets source inputs column rest (e.start+e.removed) (start+hi) (limit-e.inserted+e.removed) out else out
      let first := start+lo
      let out := if hi == lo then out else
        let origin := if first == 0 then source else row.token (column+first)
        origin.offsets inputs first (hi-lo) out
      if lo == 0 then out else row.offsets source inputs column rest off start (off+lo) out ordered

private theorem RowOrigin.offsets_after (row : RowOrigin) (source : TokenOrigin) (inputs : Bool) (column : Nat)
    (xs : List Replacement) (off start limit : Nat) (out : List Nat) (ordered : Bool)
    (clear : limit ≤ off ∨ Replacement.stop xs ≤ off) :
    row.offsets source inputs column xs off start limit out ordered = out := by
  induction xs generalizing off start limit with
  | nil => rfl
  | cons e xs ih =>
    simp only [Replacement.stop] at clear
    rw [RowOrigin.offsets]
    by_cases before : limit ≤ e.start
    · simp only [before,↓reduceIte]
      apply ih
      omega
    by_cases after : e.start + e.inserted ≤ off
    · simp only [before,after,↓reduceIte]
      apply ih
      omega
    · simp [before,after,show ¬ e.start+e.inserted < limit by omega,
        show e.start-off=0 by omega,show min limit (e.start+e.inserted)-off=0 by omega]

private abbrev RowOrigin.boundaries (row : RowOrigin) (source : TokenOrigin) (inputs : Bool) (column width : Nat) :=
  row.offsets source inputs column row.changes (column-1) 0 (column-1+width) []

@[inline] private def trailing (row : RowOrigin) (source : TokenOrigin) (inputs : Bool) (column width : Nat) :=
  if row.cache.beyond (column-1) then [] else row.boundaries source inputs column width

@[csimp] private theorem boundaries_eq : RowOrigin.boundaries = trailing := by
  funext row src inputs col width
  unfold trailing
  split
  · rename_i clear
    exact row.offsets_after src inputs col _ _ _ _ _ _ (.inr (Replacement.Cache.beyond_stop clear))
  · rfl

/-- A range has no printed operand. Its argument contains the offsets. -/
def TokenOrigin.inputOffsets (source : TokenOrigin) (width : Nat) :=
  source.offsets true 0 width []

/-- Keep the start of a supplied operand even when it precedes its first hole. -/
def RowOrigin.inputOffsets (row : RowOrigin) (source : TokenOrigin) (column width : Nat) :=
  row.boundaries source true column width

def RowOrigin.holesAt (row : RowOrigin) (column : Nat) (text : String) (source : TokenOrigin) : LocalMarks :=
  let first := row.holeAt? text.toSubstring fun _ => source
  let extra :=
    if row.fragment.isSome && text.length > 1 && Lexer.letter (Lexer.byteAt text 0) &&
        !first.any (·.width >= text.length) then
      let positions := row.boundaries source false column text.length
      positions.filterMap fun i => (row.suppliedHole? (column+i) (text.toSubstring.drop i)).map (i,·)
    else []
  match first with
  | none => extra
  | some m => (0,m) :: extra

def RowOrigin.literal? (o : RowOrigin) :=
  o.file.map fun file =>
    let roles? := o.statement?.map fun name => RoleScope.statement ⟨name,o.privateRoots.selected?.map (·.address),o.input?,o.caller,o.role.isParameter⟩
    {file,instance? := o.instance?,roles? : ModuleSite}

/-- The lexical module of a token at its first column. A literal or
    private declaration uses its provider. An argument retains the module that supplied
    it, with none denoting the instantiating file. -/
def RowOrigin.ownerAt? (o : RowOrigin) (column : Nat) (literal : Option ModuleSite) :=
  (o.token column).owner? literal

@[inline] def RowOrigin.owner? (o : RowOrigin) (column : Nat) :=
  o.ownerAt? column o.literal?

/-- Only a range needs the enclosing declaration's bindings. -/
def RowOrigin.rangeSite? (o : RowOrigin) (path : String) : Option ModuleSite :=
  if o.statement?.isSome || o.caller.isEmpty then o.literal?
  else some {file := o.file.getD path,instance? := o.instance?,roles? := some (.declaration o.input?)}

def RowOrigin.rangeOwner? (o : RowOrigin) (path : String) (column : Nat) :=
  o.ownerAt? column (o.rangeSite? path)

/-- Look up the supplying token, including its own captured roles. -/
def argumentOwner? (initial : ModuleSite) : SourcePart → Option ModuleSite
  | .argument parent key i => do
    let origin ← argumentOwner? initial parent
    let input ← (← origin.roles?).find? key
    input.owner? i
  | .caller => none
  | _ => some initial

@[inline] def ownerAt? (sites : Array RowOrigin) (site : Site) : Option ModuleSite := do
  let row ← sites[site.sourceLine-1]?
  match site.part with
  | .caller => none
  | .argument .. => argumentOwner? (← row.rangeOwner? "" site.sourceColumn) site.part
  | _ => row.owner? site.sourceColumn

private def assembledBy? (uses : List ((String × Nat) × OperandUse)) :=
  (uses.find? fun p => p.2 matches .assembly).map Prod.fst

def SuppliedInput.assembly? (arg : StatementInput) (offset : Nat) :=
  (arg.parameters.lookup offset).bind assembledBy?

/-- An unlisted start belongs to the instantiating module. -/
def SuppliedInput.part (arg : StatementInput) (parent : SourcePart) (offset : Nat) : SourcePart :=
  if (arg.owner? offset).isSome || (arg.assembly? offset).isSome then .argument parent arg.key offset else .caller

def assemblyAt? (sites : Array RowOrigin) (site : Site) : Option (String × Nat) := do
  if let .assembled file line _ := site.part then return (file,line)
  let row ← sites[site.sourceLine-1]?
  if let .argument parent key offset := site.part then
    let start ← row.rangeOwner? "" site.sourceColumn
    let owner ← argumentOwner? start parent
    let input ← (← owner.roles?).find? key
    return ← input.assembly? offset
  guard (row.fragment.isSome && !(site.part matches .caller))
  let source := row.token site.sourceColumn
  let .bound _ entry i := source | none
  (entry.bind (·.parameters.lookup i)).bind assembledBy? <|> source.extended? row site.sourceColumn

def sameScope (sites : Array RowOrigin) (a b : Site) : Bool :=
  let key := fun (site : Site) =>
    (ownerAt? sites site).map fun o => (o.file,o.instance?,o.inputs?.map (·.definition))
  key a == key b

def RowOrigin.module? (o : RowOrigin) (column : Nat) := (o.owner? column).map (·.file)

def RowOrigin.privateMark? (o : RowOrigin) (col : Nat) (text : String) : Option LocalMark := do
  let _ ← o.fragment
  guard (text.startsWith privateStem)
  let mark ← o.mark? col
  let width := mark.width
  guard (width == text.length || (privateStem.length < width && width < text.length &&
    (text.toSubstring.drop width).all fun c => c.isAlphanum || c == '_'))
  return mark

/-- One token may contain several private names. Each occurrence must
    be backed by a mark at its own source column, including after forwarding. -/
def RowOrigin.privateParts (row : RowOrigin) (column offset : Nat) : List String → LocalMarks
  | [] => []
  | piece :: pieces =>
    let name := privateStem ++ piece
    let rest := row.privateParts column (offset+name.length) pieces
    match row.privateMark? (column+offset) name with
    | none => rest
    | some m => (offset,m) :: rest

@[inline] def RowOrigin.marksAt (row : RowOrigin) (col : Nat) (text : String)
    (root : Unit → Option LocalMark) : LocalMarks :=
  if row.fragment.isNone || text.length ≤ privateStem.length || !text.contains privateStem.front then []
  else if let some mark := (if text.startsWith privateStem then root () else none).filter (·.width == text.length) then [(0,mark)]
  else match text.splitOn privateStem with
    | [] => []
    | first :: rest => row.privateParts col first.length rest

def RowOrigin.privateMarks (row : RowOrigin) (col : Nat) (text : String) :=
  row.marksAt col text fun _ => row.mark? col

structure ExpandedRow where
  text : String
  origin : RowOrigin
  deriving Inhabited

/-- Record the change of width while adding the replacement to the row. -/
def ExpandedRow.replace (row : ExpandedRow) (removed : Nat) (text : String) : ExpandedRow :=
  let edit := {start := row.text.length, removed, inserted := text.length : Replacement}
  let origin := row.origin.withChanges (edit :: row.origin.changes)
  ⟨row.text ++ text,origin⟩

structure Expansion where
  source : String
  sites : Array RowOrigin
  /-- Filename that can identify a locally defined family. Supplied templates
      cannot assert this provenance by choosing the same diagnostic filename. -/
  localFamilyFile : Option String := none

def Expansion.pack (rows : Array ExpandedRow) : Expansion :=
  {source := String.intercalate "\n" ((rows.map (·.text)).toList), sites := rows.map (·.origin)}

def Expansion.site? (e : Expansion) : Nat → Option RowOrigin
  | 0 => none
  | n + 1 => e.sites[n]?

def locateLine (origin? : Option RowOrigin) (line : Vive.Source.Line) : Vive.Source.Line :=
  match origin? with
  | none => line
  | some site =>
    {line with file := site.file <|> line.file, number := site.number, column := site.column line.column}

def Expansion.locate (e : Expansion) (line : Vive.Source.Line) :=
  locateLine (e.site? line.number) line

def RowOrigin.tokenSite (site : RowOrigin) (col : Nat) : Nat × Nat :=
  let extra? := site.role.arguments?.bind fun args => do
    let later := site.changes.length - (args.prior+1)
    let join ← site.changes[later]?
    let offset := (site.changes.take later).foldl (fun pos edit => edit.original pos) (col-1)
    guard (join.start ≤ offset && offset < join.start + join.inserted)
    args.locate? (offset - join.start)
  extra?.getD (site.number,site.column col)

namespace LocatedMessage

def Address.locate (site : RowOrigin) : Address → Nat × Address
  | .token col =>
    let p := site.tokenSite col
    (p.1,.token p.2)
  | addr => (site.number,addr)

/-- Remap the primary diagnostic while preserving its category, reason
    and any additional detail. Only the current input file participates. -/
def locate (site? : Nat → Option RowOrigin) (file : Option String) (message : String) :=
  match read file message with
  | some (line,addr,text) =>
    match site? line with
    | some site =>
      let p := addr.locate site
      render (site.file <|> file) p.1 p.2 text
    | none => message
  | none => message

end LocatedMessage

def Expansion.locateError (e : Expansion) (file : Option String) :=
  LocatedMessage.locate e.site? file

end Vive.Surface.Frame

namespace Vive.Source

structure Issuer where
  call : String × Surface.Frame.FamilyInstance
  line : Nat

abbrev Issuers := Std.TreeMap String Issuer

/-- A type and a code family can have the same name and different issuers. -/
structure Issued where
  nominal : Issuers := {}
  codes : Issuers := {}
  tables : Issuers := {}
  deriving Inhabited

/-- Types can refer forward. A catalog operand sees only earlier declarations. -/
def Issuers.owns (names : Issuers) (owner : Surface.Frame.ModuleSite) (name : String)
    (before? : Option Nat := none) :=
  owner.instance?.any fun i => names[name]?.any fun src =>
    src.call == (owner.file,i) && before?.all (src.line < ·)

end Vive.Source
