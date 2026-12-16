-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Core.DeferredIndex
import Vive.Surface.Frame.Family.LiteralTable
import Vive.Surface.Frame.Family.Output
import Vive.Surface.Frame.Family.Columns
import Vive.Surface.Frame.Family.Fragment
import Vive.Surface.Frame.VariantCodes
import Vive.Surface.Frame.Logical.Static.Elements
import Vive.Source.Headers

namespace Vive.Surface.Frame.CodeProjection
open scoped Vive.Analysis.ResultOrder
open FamilyOutput (InstanceScope)

/-- Raw directives in a projected fragment keep the same selector
    origins as statement fragments, including forwarded operands. -/
def fragmentScope (codes : Codes) (source : Expansion)
    (instances : Thunk (Std.HashMap FamilyInstance Source.FileExports) := .pure {}) : Codes :=
  let {declaration?,..} := codes
  let owner? := (FamilyOutput.RowAuthor.fragment source.sites).at?
  {codes with owner?,fragmentSites := source.sites, definition? := fun t => do
    let owner ← owner? t
    owner.instance?.bind (instances.get[·]?) <|> declaration? owner.file}

structure ProductSource where
  path : String
  image : Expansion
  rows : Source.LocalNames.Members
  offset : Nat

/-- Keep emitted sources without retaining a snapshot of every catalog.
    An alias may name a product emitted by a different declaration. -/
structure ProductInputs where
  types : TypeNames
  inputs : List ProductSource := []
  mayReadCatalog : Bool := false
  owners : Std.TreeMap String (String × ProductSource × Source.Rows.HeaderRow) := {}

private def aliasRow (row : Source.Rows.HeaderRow) :=
  Source.RowHead.begins (Source.RowHead.bare row.slice) ["type"]

def ProductInputs.add (p : ProductInputs) (path : String) (e : Expansion)
    (data : Source.LocalNames.Inventory) (offset : Nat) : ProductInputs := Id.run do
  if data.nominal.isEmpty then return p
  -- A spread or count can read a catalog at the selector's site.
  let mayReadCatalog := p.mayReadCatalog || e.source.contains '.' || Text.hasPair e.source ':'
  let input : ProductSource := ⟨path,e,data.nominal,offset⟩
  let mut owners := p.owners
  for (n,_,row) in data.nominal do
    owners := owners.insert (p.types.getD n n) (n,input,row)
  return {p with owners,mayReadCatalog,inputs := input :: p.inputs}

/-- Repeated copies read a layout once from their common lexical scope. -/
def savedLayout (lookup : String → Option RecordShape)
    (slots : Std.DTreeMap String fun name => Thunk {x // x = lookup name}) (name : String) :=
  match slots.get? name with
  | some layout => layout.get.val
  | none => lookup name

/-- Pass the prepared scope as a value so field reads share its first
    evaluation. Only the requested alias needs a specialized layout. -/
def aliasLayout (scope : Thunk Source.Headers.Products) (name : String) :=
  let {shapes,calls} := scope.get
  let key := Core.TypeExpr.nominalKey name
  let alias := (calls.layoutScope? shapes).bind (·.alias? key)
  alias.bind (calls.aliasShape? shapes key) <|> shapes.declared? name

private def referencedTypes (bound : List String) : Core.TypeExpr → List String
  | .integer _ => []
  | .array _ t => referencedTypes bound t
  | .app n args => if bound.contains n then [] else
      Core.TypeExpr.nominalKey n :: args.flatMap (referencedTypes bound)

def aliasInputs? : List String → Option (List String)
  | ["type",lhs,"=",ty] => do
    let args ← if lhs.back == '>' then (Core.declaredName lhs).toOption.map Prod.snd else some []
    return referencedTypes args (← (Core.TypeExpr.read ty).toOption)
  | _ => none

/-- Resolve each dependency against the declarations in force at this site.
    Only reachable emitted layouts and provider aliases contribute. -/
private def bindLayouts (prior : Source.Headers.Products)
    (emitted : String → Option Source.Headers.Products) (keys : List String) : Source.Headers.Products :=
  let find := fun name =>
    let own? := emitted name
    let calls := own?.elim prior.calls (·.calls)
    let alias? := (calls.typeOrigins[name]?.bind List.head?).filter fun row =>
      row.words.head? matches some "type" | some "domain"
    (own?,alias?)
  let add := fun (acc : Source.Headers.Products) (item : Option Source.Headers.Products × Option Source.Line) =>
    let shapes := item.1.elim acc.shapes (acc.shapes.includeDirect ·.shapes)
    let hosts := item.1.elim acc.calls.hostNames (fun src => src.calls.hostNames ++ acc.calls.hostNames)
    let aliases := item.2.elim acc.calls.aliases (· :: acc.calls.aliases)
    ({shapes,calls := {acc.calls with aliases,hostNames := hosts}} : Source.Headers.Products)
  let initial := {prior with calls := {prior.calls with aliases := []}}
  let found := (Analysis.Reachable.foldFromRoots keys find
    (fun item => .ok ((item.2.bind fun row => aliasInputs? row.words).getD [])) add initial).toOption
  let h := found.elim prior (·.value)
  {h with calls := h.calls.bindAliases}

def ProductInputs.index (p : ProductInputs) (codes : Codes) : Source.Headers.ProductIndex := Id.run do
  let prior := codes.products.get
  let newest :: older := p.inputs | return prior
  let initial : Source.Headers.Products := {shapes := {prior.shapes with captured := {}}}
  let read := fun row (acc : Source.Headers.Products) (src : ProductSource) =>
    let e := src.image
    acc.read src.path src.rows p.types (fragmentScope codes e) e codes.issued.get true row src.offset
  let headers := prior.headers.map fun source => p.inputs.reverse.foldl (read none) source
  let emitted := fun (skip : Option Nat) key => do
    let (_,src,row) ← p.owners[key]?
    guard (skip != some src.offset)
    return read (some row) {} src
  -- Adjacent selectors share a prepared batch. If an alias names an
  -- earlier declaration, bind it using the names in force here.
  let batch := Core.deferredIndex fun _ =>
    let base := prior.headers.get
    let h := read none base newest
    if older.isEmpty && base.calls.aliases.isEmpty then {h with calls := h.calls.bindAliases} else
    let roots := newest.rows.toList.filterMap fun (n,_,row) =>
      if aliasRow row then some (p.types.getD n n) else none
    bindLayouts h (emitted (some newest.offset)) roots
  let lookup := fun key =>
    match p.owners[key]? with
    | none => initial.shapes.declared? key
    | some (_,input,row) =>
      if !aliasRow row then (read (some row) initial input).shapes.declared? key
      else if input.offset == newest.offset then aliasLayout batch key
      else aliasLayout (.pure (bindLayouts prior.headers.get (emitted none) [key])) key
  -- A newly emitted name maps to itself until the file binds its symbols.
  let name? := fun key => prior.name? key <|> (p.owners[key]?.map Prod.fst).filter (· == key)
  return {shapes := {captured := p.types, indirect := some lookup}, headers,name?}

/-- Index only the rows emitted since the last projection. Field selectors
    are the only consumers that force the nominal index. -/
structure Prefix where
  stop : Nat := 0
  groups : Codes := {}
  products : Thunk ProductInputs := groups.products.map fun prior => {types := prior.shapes.captured}
  layouts : Thunk Source.Headers.ProductIndex := groups.products
  region : Source.Rows.Section := .declarations

def Prefix.codes (p : Prefix) (repeated := false) : Codes :=
  let {groups,products,layouts,..} := p
  {groups with products := products.map fun pending =>
    let index := if pending.mayReadCatalog then pending.index groups else layouts.get
    let indirect := index.shapes.indirect.map fun lookup =>
      if repeated then savedLayout lookup (pending.owners.inner.map fun name _ => Thunk.mk fun _ => ⟨lookup name,rfl⟩)
      else lookup
    {index with shapes.indirect := indirect}}

def bindCatalog (scope : Codes) (src : Array ExpandedRow)
    (lines : Array String) (i : Nat) (d : Source.Declaration) (offset : Nat) := do
  unless FamilyColumns.generated scope (fun n => src[n-1]?.map ExpandedRow.origin) d do return d
  let stop := FamilyBody.nextStart lines (fun s => Source.Rows.topLevel s.toSubstring) (i+1)
  FamilyColumns.bind scope d (src.extract i stop) offset

/-- Pending catalogs retain their preceding declarations. Keep interleaved
    additions in the same persistent tree instead of copying whole indexes. -/
def retain (prior updated : Codes) (name : String) : Codes :=
  let {rendered,..} := prior
  if rendered.isEmpty || prior.direct.contains name || prior.staticTables.contains name then updated else
  let value := Thunk.pure (updated.group? name,updated.namedRows? name)
  {prior with rendered := rendered.insert name value}

def Prefix.advance (p : Prefix) (path : String) (rows : Array ExpandedRow) (offset := p.stop) : Except String Prefix := do
  let src := rows.extract p.stop rows.size
  if src.isEmpty then return {p with stop := rows.size}
  let lines := src.map (·.text)
  let expanded := Expansion.pack src
  let data := Thunk.mk fun _ => Source.LocalNames.inventory expanded.source
  let issued := p.groups.issued.map fun prior => Source.issuedDeclarations expanded data.get prior offset
  let mut next := p
  let mut names := false
  for i in [:lines.size] do
    let row := lines[i]!
    let (region,header) := next.region.advance row.toSubstring
    next := {next with region}
    if !header then continue
    if Source.staticTable row.toSubstring then
      let d ← (LiteralTable.capture path lines i).mapError (expanded.locateError (some path))
      let groups := next.groups.includeTable {d with header := expanded.locate d.header}
      next := {next with groups := retain next.groups groups d.header.words[2]!}
      continue
    if variantHead row.toSubstring then
      names := true
      let stop := FamilyBody.nextStart lines (fun s => Source.Rows.topLevel s.toSubstring) (i+1) (FamilyBody.after row 0)
      let text := String.intercalate "\n" (lines.extract i stop).toList
      let d ← (Source.Headers.indentedProduct path text (i+1) {} (indexOnly := true)).mapError (expanded.locateError (some path))
      let groups := next.groups.includeVariant (expanded.locate d.header)
      next := {next with groups := (TypeNames.declared? d).elim groups (retain next.groups groups)}
      continue
    unless Source.codesHead row.toSubstring do
      names := names || Source.LocalNames.candidate row.toSubstring
      continue
    let d := CodeLookup.capture path lines i (Source.catalogWords row.toSubstring)
    let d ← (bindCatalog {next.groups with issued} src lines i d offset).mapError (expanded.locateError (some path))
    let header := {d.header with content := .text (Source.codeParts d.header.words).1}
    let book ← CodeColumns.qualify {d with header := expanded.locate header, body := d.body.map expanded.locate} id
    let (updated,_) ← CodeColumns.declare next.groups book
    next := {next with groups := retain next.groups updated book.header.words[1]!}
  let groups := {next.groups with issued}
  let prior := p.products
  let products := if names then Core.deferredIndex fun _ => prior.get.add path expanded data.get offset else prior
  let layouts := if names then products.map (·.index groups) else p.layouts
  return {next with stop := rows.size,products,layouts,groups}

/-- Each projected catalog is bound against its own preceding declarations.
    Parse its rendered rows only if another selector needs that name. -/
def Prefix.publish (p : Prefix) (path : String) (rows : Array ExpandedRow) (inlineOnly := false) := Id.run do
  let some r := rows[0]? | return p
  let head := r.text.toSubstring
  let (region,true) := p.region.advance head | return p
  let kind := match Source.catalogWords head,inlineOnly with
    | ["static","table",n],false => some (Source.memberName n,false)
    | ["codes",n],false | "codes"::n::"="::_::_,true => some (n,true)
    | _,_ => none
  let some (name,codes) := kind | return p
  let {groups,stop,region := prior,..} := p
  let read := Thunk.mk fun _ =>
    let books : Prefix := {groups,region := prior}
    match books.advance path rows stop with
    | .ok q => (q.groups.group? name, q.groups.namedRows? name)
    | .error issue => (none,some (.invalid issue))
  let {rendered,issued,..} := groups
  let issued := match r.origin.owner? 1 with
    | some ⟨file,some i,_⟩ => issued.map fun seen =>
      if codes then {seen with codes := seen.codes.insert name ⟨(file,i),stop+1⟩}
      else {seen with tables := seen.tables.insert name ⟨(file,i),stop+1⟩}
    | _ => issued
  let groups := {groups with issued,rendered := rendered.insert name read}
  return {p with stop := stop + rows.size,region,groups}

/-- An inline vocabulary is complete on its header. Treat it like a
    completed projection without indexing intervening namespace markers. -/
def Prefix.emitted (p : Prefix) (path : String) (rows : Array ExpandedRow) :=
  if p.stop+1 != rows.size then p else
  let head := rows[p.stop]!.text.toSubstring
  if head.trimLeft.isEmpty then {p with stop := rows.size,region := (p.region.advance head).1}
  else if !p.groups.rendered.isEmpty && Source.codesHead head then
    p.publish path (rows.extract p.stop rows.size) true
  else p

def selectTokens (codes : Codes) (path : String) (ts : Array Token) (env : Substitution.Bindings) :
    Except String Family :=
  FamilyDirective.loop (Thunk.pure (.ok codes)) path (rowTemplate ts) env codes.fragmentSites

def indent (row : ExpandedRow) := FamilyBody.padding row.text

/-- A table tuple keeps each row's token gaps, including the attached
    type in `i8(-1)`. Stop at a broken literal before another row can close it. -/
def tupleParts : List ExpandedRow → List String
  | [] => []
  | r :: rest =>
    let text := r.text.trimLeft
    if (Source.Rows.plainDepth text.toSubstring 0).isSome then text :: tupleParts rest else
    match lex "" text r.origin.number with
    | .error _ => [text]
    | .ok ts => text.take (FamilyFragment.Invocation.endColumn ts.pop - 1) :: tupleParts rest

@[inline] private def memberInputs? (row : ExpandedRow) : Option (List Replacement) := do
  let prior ← row.origin.fragment
  guard (!prior.inputs.isEmpty && row.text.contains '(')
  return prior.inputs

/-- Carry an inserted operand past later replacements. If one edits
    the operand itself, it no longer supplies a whole cell. -/
def memberStart? (width pos : Nat) : List Replacement → Option Nat
  | [] => some pos
  | edit :: rest =>
    if pos + width ≤ edit.start then memberStart? width pos rest
    else if edit.start + edit.removed ≤ pos then memberStart? width (pos-edit.removed+edit.inserted) rest
    else none

/-- Ordered insertions leave each preceding operand where it was written. -/
def orderedInputs : List Replacement → Bool
  | a :: b :: rest => a.start + a.inserted ≤ b.start && orderedInputs (b :: rest)
  | _ => true

/-- A catalog consumes digits at the supplied operand's final position. -/
def memberText (row : ExpandedRow) : String := Id.run do
  let some inputs := memberInputs? row | return row.text
  let text := row.text.toSubstring
  let args := inputs.reverse
  let ordered := orderedInputs args
  let changes := row.origin.changes.reverse
  let mut edits := if ordered then changes else args ++ changes
  let mut out := ""
  -- Replacements count characters. Keep the byte cursor moving even
  -- across unchanged cells so Unicode prefixes are scanned once.
  let mut first := 0
  let mut byte := text.startPos
  let mut copied := byte
  for arg in args do
    if !ordered then edits := edits.drop 1
    let some start := memberStart? arg.inserted arg.start edits | continue
    let rest := if start < first then text.drop start else
      ({text with startPos := byte} : Substring).drop (start-first)
    if rest.startPos < copied then continue
    let raw := rest.take arg.inserted
    first := start + arg.inserted
    byte := raw.stopPos
    unless integerCandidate row.text raw.startPos.byteIdx raw.stopPos.byteIdx do continue
    let some n := primitiveCell? raw.toString | continue
    out := out ++ row.text.extract copied raw.startPos ++ toString n
    copied := byte
  if copied == text.startPos then return row.text
  return out ++ row.text.extract copied text.stopPos

def memberLine (grouped : Bool) (row : ExpandedRow) (more : List ExpandedRow) : Source.Line :=
  if grouped then
    let words := (row::more).flatMap fun r => Source.tokens (memberText r)
    Source.Headers.memberRow ⟨row.origin.number,words,none,1⟩
  else ⟨row.origin.number,tupleParts (row::more),none,1⟩

def cellSites (scope : InstanceScope) (sites : Array RowOrigin) (rows : List ExpandedRow) :=
  match scope.source? with
  | some (.declaration _ _,_) => FamilyColumns.sources rows fun r col => (scope.locate r).origin.owner? col
  | _ =>
    if sites.isEmpty then .source else FamilyColumns.sources rows fun r col =>
      let o := (scope.locate r).origin
      o.ownerAt? col (sites[o.number-1]?.bind (·.owner? (o.column col)))

/-- Share a member's cells after substituting each physical operand.
    A literal table retains its tuple. Both use the first row's site. -/
@[inline] def members (grouped : Bool) (row : ExpandedRow) (more : List ExpandedRow)
    (scope : InstanceScope) (sites : Array RowOrigin) : List ExpandedRow :=
  if more.isEmpty && (!grouped || (row.text.toSubstring.trimLeft.front != '(' && (memberInputs? row).isNone)) then [row] else
    let line := memberLine grouped row more
    let entries := if grouped then CodeColumns.groupedRow line else [line]
    let role := if grouped then cellSites scope sites (row::more) else .source
    entries.map fun child =>
      {text := "  " ++ String.intercalate " " child.words, origin := {number:=row.origin.number,role}}

/-- Catalogs and declaration bodies share a selector. Parentheses continue
    a binding, guard or loop across physical rows. -/
def keyword? (lines : Array String) (i : Nat) : Option String :=
  FamilyDirective.control? lines[i]!.toSubstring.trimLeft

inductive Header where
  | loop (input : Thunk (Except String (FamilyDirective.LoopInput × Nat)))
  | staged (input : Thunk (Nat × Except String (Array Token)))
  | plain

/-- An inline list cannot select an earlier declaration. -/
def Header.readsBooks : Header → Bool
  | .loop input => input.get.toOption.any fun ((_,c),_) => c.tokens[c.pos]!.text != "["
  | .staged _ => true
  | .plain => false

def readHeader (path : String) (lines : Array String) (i : Nat) : Header :=
  let key := keyword? lines i
  if key == some "for" then .loop (Thunk.mk fun _ => do
    let (ts,stop) ← StaticBlock.header path lines i
    return (← FamilyDirective.loopInput path (rowTemplate ts),stop))
  else if FamilyDirective.staged key then .staged (Thunk.mk fun _ =>
    let (stop,ts) := selectorInput path 1 lines i
    (stop,rowTemplate <$> ts))
  else .plain

structure RowIndex (α : Type) where
  first : Nat
  raw : Nat → α
  slots : Array α

@[inline] def RowIndex.of (raw : Nat → α) (first stop : Nat) : RowIndex α :=
  let slots := Array.ofFn fun i : Fin (stop-first) => raw (i+first)
  ⟨first,raw,slots⟩

def RowIndex.read (h : RowIndex α) (i : Nat) :=
  match (if i < h.first then none else h.slots[i-h.first]?) with
  | some input => input
  | none => h.raw i

/-- Pass a stored index to the reader so copies share its first evaluation. -/
def RowIndex.deferred (h : Thunk (RowIndex α)) (i : Nat) := h.get.read i

def RowIndex.value (h : Thunk (RowIndex (Thunk α))) (i : Nat) := (h.get.read i).get

/-- Classify each row once. On first use, normalize the header and read
    its loop binders. Each visit resolves the selector in its own scope. -/
def headers (path : String) (lines : Array String) (first stop : Nat) :=
  RowIndex.of (readHeader path lines) first stop

def action (codes : Codes) (path : String) (lines : Array String) (i : Nat)
    (env : Substitution.Bindings) (previous : Option Bool) (read := readHeader path lines) :
    Except String (Option (Nat × FamilyDirective.Action)) := do
  match read i with
  | .plain => return none
  | .loop input =>
    let (head,stop) ← input.get
    let f ← FamilyDirective.selectLoop (Thunk.pure (.ok codes)) head env codes.fragmentSites
    return some (stop, .rows f none)
  | .staged input =>
    let header := input.get
    let d ← FamilyDirective.readTokens path (← header.2) env (Thunk.pure (.ok codes)) previous codes.fragmentSites
    return some (header.1,d)

/-- All copies of a projection share the physical operand sites.
    Only a new logical row can close the current selection. -/
def continuations (rows : List ExpandedRow) : Std.HashSet Nat := Id.run do
  let mut sites := {}
  let mut depth := 0
  for row in rows do
    if depth != 0 then sites := sites.insert row.origin.number
    depth := Source.Rows.nesting row.text.toSubstring depth
  return sites

@[inline] def follows (sites : Std.HashSet Nat) (block : Bool) (margin : Nat) (row : ExpandedRow) :=
  block && margin < indent row || sites.contains row.origin.number

def bindMore (margin : Nat) (env : Substitution.Bindings) (r : ExpandedRow) :=
  Substitution.instantiate r.origin r.text (min margin (indent r)) env "  "

/-- Codes and attributes consume an integer's digits. Tables and
    fragment arguments keep the type for later expressions. -/
def cellBindings (grouped : Bool) (env : Substitution.Bindings) (call : Bool) :
    Option Substitution.Bindings :=
  if call || !grouped || env.isEmpty then none else
    env.fold (fun cells key value => match primitiveCell? value with
      | none => cells
      | some n => some ((cells.getD env).insert key (toString n))) none

abbrev NumberedCells (grouped : Bool) (env : Substitution.Bindings) :=
  { cells : Option Substitution.Bindings // cells = cellBindings grouped env false }

/-- The resolved name explicitly selects this column. A protected
    spelling can also fill an otherwise unbound plain hole. -/
def selectedAliases (env : Substitution.Bindings) (key name value : String)
    (aliases : List (String × String)) :=
  let alias := "{" ++ Family.unbraced value ++ "}"
  let aliases := if value == name || !env.contains alias then (key,alias) :: aliases else aliases
  if value.front != '`' then aliases else
  let plain := Source.memberName value
  let hole := "{" ++ plain ++ "}"
  if env.contains hole || env.contains plain then aliases else (key,hole) :: aliases

/-- Resolve the supplied names before entering the row. A selected
    operand can supply a helper's binder, so distinctness is checked
    after this selection as well as on the written header. -/
def columnAliases (sites : Array RowOrigin) (env : Substitution.Bindings) (header : Header) :
    Option (List (String × String)) := Id.run do
  if sites.isEmpty then return some []
  let .loop input := header | return some []
  let .ok ((b,c),_) := input.get | return some []
  let mut aliases := []
  let mut roles : Substitution.Bindings := {}
  for i in [2:c.pos-1] do
    let t := c.tokens[i]!
    let key := ((Family.wholeHole? t).filter b.names.contains).getD t.text
    let label := Family.unbraced key
    unless label.startsWith privateStem do continue
    let some row := sites[t.sourceLine-1]? | continue
    let some mark := row.mark? (t.sourceColumn+(key.front == '{').toNat) | continue
    let some name := mark.spelling? | do
      if let .bound role _ _ := row.token t.sourceColumn then roles := roles.insert key role
      continue
    let source := Family.unbraced name
    let suffix := label.drop mark.width
    let value := if name.contains '{' && !Family.bracedName name then
        let arg := row.fragment.bind (·.keys[privateSymbol (label.take mark.width)]?)
        FamilyFragment.columnName {t with text := name} (arg.getD {}).marks fun part =>
          (Substitution.interpolation env (part ++ suffix)).getD ("{" ++ part ++ "}")
      else if name.front == '{' && source.startsWith privateStem then
        (Substitution.interpolation env (source ++ suffix)).getD name
      else bindName env name
    roles := roles.insert key value
    aliases := selectedAliases env key name value aliases
  if !roles.isEmpty && b.names.size > 1 then
    let names := Family.boundNames true (b.names.toList.map fun k => roles.getD k k)
    unless Vive.allDistinct (names.map Family.roleKey) do return none
  return some aliases

def aliasValues (names : List (String × String)) (env : Substitution.Bindings) :=
  names.foldl (fun acc (key,name) => (env[key]?).elim acc (acc.insert name)) env

/-- Both names read the same cell in its supplying module. -/
def bindAliases (names : List (String × String)) (row : InstanceScope) : InstanceScope :=
  let keys := names.foldl (fun acc (key,name) => FamilyOutput.bindKey acc name row.keys[key]?) row.keys
  {row with keys, values := aliasValues names row.values}

def emit (grouped : Bool) (codes : Codes) (path : String) (lines : Array String) (sites : Std.HashSet Nat)
    (scope : InstanceScope) (margin : Nat) (rows : List ExpandedRow) (out : Array ExpandedRow) (previous : Option Bool := none)
    (read := readHeader path lines)
    (digits : Option (NumberedCells grouped scope.values) := none) : Except String (Array ExpandedRow) := do
  let row :: tail := rows | return out
  let site := Site.atPosition row.origin.number (indent row+1)
  unless indent row == margin do failAt path site "S_SYNTAX" "inconsistent code row indentation"
  let env := scope.values
  let lexical := if scope.source?.isSome then scope.codes codes else codes
  match ← action lexical path lines (row.origin.number-1) env previous read with
  | none =>
    let bind := fun values => Substitution.instantiate row.origin row.text margin values "  "
    let head := bind env
    let invokes := FamilyFragment.invokes head
    -- Ordinary members share the numbered cells of this scope.
    -- A fragment call still receives its typed arguments.
    let digits := if invokes then digits else digits <|> some ⟨cellBindings grouped env false, rfl⟩
    let cells := if invokes then none else digits.bind (·.val)
    let bound := cells.elim head bind
    let call := if cells.isSome then FamilyFragment.invokes bound else invokes
    let (body,rest) := tail.span (follows sites call margin)
    let more := body.map (bindMore margin (cells.getD env))
    let entries := if call then bound::more else members grouped bound more scope codes.fragmentSites
    emit grouped codes path lines sites scope margin rest (entries.foldl (fun acc r => acc.push (scope.locate r)) out) none read digits
  | some (stop, .binding name value) =>
    emit grouped codes path lines sites (scope.insert name value) margin (tail.dropWhile (·.origin.number ≤ stop)) out none read
  | some (stop, .rows f test) =>
    let rest := tail.dropWhile (·.origin.number ≤ stop)
    let (body,next) := rest.span (follows sites true margin)
    let first :: _ := body | failAt path site "S_SYNTAX" "expected an indented code row"
    let child := indent first
    let some names := columnAliases codes.fragmentSites scope.values (read (row.origin.number-1))
      | failAt path site "S_SYNTAX" "duplicate family parameter"
    let out ← (scope.plan f lines).foldM out fun acc env =>
      emit grouped codes path lines sites (bindAliases names env) child body acc none read
    emit grouped codes path lines sites scope margin next out test read digits
partial_fixpoint

def bodyRows (lines : Array String) (first : Nat) (sources : Array RowOrigin := #[]) : List ExpandedRow :=
  (lines.toList.zipIdx first).filterMap fun (text,number) =>
    if !FamilyBody.content text then none else
    let fragment := if sources.isEmpty then none else sources[number-1]?.map fun row =>
      {source:=text,keys:={},inputs:=row.changes : LocalRow}
    some {text,origin:={number,fragment}}

/-- Resolve one contribution after substituting its enclosing loop. Project
    the fragment's own loops over its physical rows, reporting a malformed
    body at its authored site. Generated members identify their invocation. -/
def contributed (grouped : Bool) (sites : Array RowOrigin) (line : Nat) (r : ExpandedRow) : ExpandedRow :=
  let role := if !grouped || r.origin.role matches .columns _ then r.origin.role else cellSites {} sites [r]
  {text:=r.text,origin:={number:=line,role}}

def contribution (grouped : Bool) (path : String) (families : TemplateScope) (codes : Codes)
    (move : RowOrigin → RowOrigin) (row : ExpandedRow) (body : List ExpandedRow) : Except String (Array ExpandedRow) := do
  let invocation := (row :: body).map fun r => {r with origin := move r.origin}
  let prepared : FamilyPass.Prepared := ⟨families,false,invocation.toArray,Thunk.pure (.ok codes)⟩
  let some source ← FamilyFragment.finish path prepared false | return #[row]
  let lines := Source.Rows.fields source.source
  let rows := bodyRows lines 1 source.sites
  let read := (headers path lines 0 lines.size).read
  let scope : InstanceScope := {source? := some (.fragment source.sites,lines)}
  let members_ ← (emit grouped {codes with fragmentSites := source.sites} path lines (continuations rows) scope 2 rows #[] none read).mapError
    (source.locateError (some path))
  return members_.map (contributed grouped source.sites row.origin.number)

/-- A shared name list can emit a row spelled `expand ...`. An
    invocation, including a bound command, comes from outside such a list. -/
def calls (lines : Array String) (row : ExpandedRow) :=
  FamilyFragment.invokes row && lines[row.origin.number-1]!.toSubstring.trimLeft.front != '('

/-- Bind each supplied block to its own invocation after the outer table
    selectors have run. The ordinary fragment expander owns splicing. -/
def contribute (grouped : Bool) (path : String) (families : TemplateScope) (codes : Codes)
    (lines : Array String) (sites : Std.HashSet Nat) (move : RowOrigin → RowOrigin) (rows : List ExpandedRow) (out : Array ExpandedRow) : Except String (Array ExpandedRow) := do
  let row :: rest := rows | return out
  if calls lines row then
    let (body,next) := rest.span (follows sites true (indent row))
    let fresh ← contribution grouped path families codes move row body
    contribute grouped path families codes lines sites move next (out ++ fresh)
  else contribute grouped path families codes lines sites move rest (out.push row)
partial_fixpoint

def fragments (grouped : Bool) (path : String) (families : TemplateScope) (codes : Codes)
    (lines : Array String) (sites : Std.HashSet Nat) (move : RowOrigin → RowOrigin) (rows : Array ExpandedRow) : Except String (Array ExpandedRow) := do
  unless rows.any (calls lines) do return rows
  contribute grouped path families codes lines sites move rows.toList #[]

/-- Two operands with the same spelling can select different catalogs.
    Consume their suppliers in order as the row reader reaches each one. -/
def nextPiece (scope : Codes) (sites : List ByteOperand) (token : String) :=
  match sites with
  | key :: rest =>
    if token == key.token then ((scope.labelReader key.owner? none key.family).getD scope,rest)
    else (scope,sites)
  | [] => (scope,sites)

/-- After expansion, publish ordinary byte literals, including in lookup keys. -/
def splicePieces (scope : Codes) (sites : List ByteOperand) (inside : Bool) :
    List String → Except String (List String)
  | [] => return []
  | token :: rest => do
    let input := nextPiece scope sites token
    let piece ← if inside then CodeColumns.projectedPiece input.1 token else pure token
    let active := token == "(" || (inside && token != ")")
    return piece :: (← splicePieces scope input.2 active rest)

/-- Remove quotes from a component only after the enclosing
    columns have selected their names and suppliers. -/
private def selectedPath (path : String) :=
  if !path.contains '`' then path else
  ".".intercalate ((path.splitOn ".").map fun part =>
    (Logical.renderedName (Site.token default part)).text)

def selectedWord (word : String) : String := Id.run do
  if !word.contains '`' || Core.ByteLiterals.quoted word then return word
  if word.startsWith ".." then return ".." ++ selectedPath (word.drop 2)
  let some (offset,book,key) := CodeColumns.operand? word | return word
  return word.take offset ++ selectedPath book ++ "::" ++ selectedPath key

def selectedPieces (quoted : Bool) (sites : List ByteOperand) (words : List String) :=
  if !quoted then (sites,words) else
  let sites := sites.map fun key =>
    {key with token := selectedWord key.token,family := selectedPath key.family}
  (sites,words.map selectedWord)

def spliceRow (scope : Codes) (path : String) (row : ExpandedRow) : Except String ExpandedRow := do
  let quoted := row.text.contains '`'
  unless quoted || row.text.contains '.' && row.text.contains '(' do return row
  let words := Source.tokens row.text
  let role := FamilyColumns.single row
  let sites := FamilyColumns.pieces row role
  let input := selectedPieces quoted sites words
  match splicePieces scope input.1 false input.2 with
  | .ok pieces =>
    if pieces == words then return row
    return ⟨"  " ++ String.intercalate " " pieces,{number:=row.origin.number,role}⟩
  | .error msg => failAt path (Site.atPosition row.origin.number (indent row+1)) "S_SYNTAX" msg

def locate (path : String) (move : RowOrigin → RowOrigin) :=
  LocatedMessage.locate (fun n => some (move {number:=n})) (some path)

def materialize (grouped : Bool) (path : String) (families : TemplateScope) (scope : Codes)
    (lines : Array String) (sites : Std.HashSet Nat) (move : RowOrigin → RowOrigin) (rows : Array ExpandedRow) : Except String (Array ExpandedRow) := do
  let rows ← fragments grouped path families scope lines sites move rows
  if grouped then (rows.mapM (spliceRow scope path)).mapError (locate path move) else return rows

def label (r : ExpandedRow) := (Source.tokens r.text).head!.takeWhile (· != '=')

def byName (rows : Array ExpandedRow) :=
  let keys := rows.toList.map fun r => (label r,r)
  ((keys.mergeSort (·.1 ≤ ·.1)).map Prod.snd).toArray

/-- A bare columns header takes its fields from the following indented
    block. Both spellings produce the same ordered schema and code rows. -/
def collectColumns : List ExpandedRow → List ExpandedRow
  | [] => []
  | schema :: rows =>
    if Source.tokens schema.text != ["columns"] then schema :: rows else
    let child := fun r => indent r > indent schema
    let fields := rows.takeWhile child
    let pieces := fields.flatMap fun r => Source.tokens r.text
    {schema with text := schema.text ++ " " ++ String.intercalate " " pieces} :: rows.dropWhile child

structure Result (pos size : Nat) where
  next : Nat
  progress : pos < next ∧ next ≤ size
  rows : Array ExpandedRow
  books : Prefix

def rawHeader (lines : Array String) (pos : Nat) := (Source.catalogWords (lines[pos]?.getD "").toSubstring).drop 1

/-- Token tables use the same indented row producer, then publish
    their header and cells to the existing literal reader. -/
def layoutOf (raw : List String) :=
  if raw.head? == some "table" then some [] else (Source.catalog raw).schema?

def published (raw : List String) (exported : Bool) :=
  let words := if raw.head? == some "table" then "static" :: raw.dropLast else raw
  if exported then "pub" :: words else words

def bindColumns (scope : InstanceScope) (schema : ExpandedRow) :=
  if scope.values.isEmpty then schema else
  let fields := Substitution.scan schema.text scope.values 0 0 ⟨"",{number:=0}⟩
  let role := match scope.source? with
    | some (.declaration owner _,_) => FamilyColumns.single (scope.record owner.file schema.text fields)
    | _ => .source
  {schema with text := fields.text, origin.role := role}

def expand (path : String) (lines : Array String) (pos : Nat)
    (previous : Array ExpandedRow) (p : Prefix) (families : TemplateScope)
    (scope : InstanceScope := {}) (move : RowOrigin → RowOrigin := id) : Except String (Result pos lines.size) := do
  let start := move {number:=pos+1}
  let owner := start.file.getD path
  let site := Site.atPosition start.number 1
  let raw := rawHeader lines pos
  let layout := layoutOf raw
  let endAt := fun s : String => Source.Rows.topLevel s.toSubstring
  let stop := FamilyBody.nextStart lines endAt (pos+1)
  if h : stop ≤ lines.size then
    let exported := Source.RowHead.begins lines[pos]!.toSubstring ["pub"]
    let header : ExpandedRow := ⟨String.intercalate " " (published raw exported),{number:=pos+1}⟩
    let rows := bodyRows (lines.extract (pos+1) stop) (pos+2)
    let schema :: rest := collectColumns rows | failAt owner site "S_SYNTAX" "expected members after static codes"
    let index ← p.advance path previous
    let columnRow := Thunk.mk fun _ => bindColumns scope schema
    let fields := layout.getD (Source.tokens columnRow.get.text)
    let attributes := fields.head? == some "columns"
    if attributes && !fields.tail.any (·.contains ':') then
      failAt owner site "S_SYNTAX" "expected columns after static codes"
    let body := if attributes && layout.isNone then rest else rows
    let sorted := body.head?.any fun row => Source.tokens row.text == ["order","by","name"]
    let grouped := raw.head? != some "table"
    let entries := if sorted then body.drop 1 else body
    let read := (headers path lines (pos+1) stop).read
    let sites := continuations entries
    let expanded ← (emit grouped index.codes path lines sites scope (indent schema) entries #[] none read).mapError (locate path move)
    let expanded ← materialize grouped path families index.codes lines sites move expanded
    let entries := if sorted then byName expanded else expanded
    let data := if layout.isSome then entries else
      (if attributes then #[columnRow.get] else #[]) ++ entries
    let intro_ ← if ((Source.codeParts raw).1.drop 2).contains "lookup" then do
      let src := #[header] ++ data
      let siteOf := fun n => src[n-1]?.map fun r => move r.origin
      let lookup ← (CodeLookup.expand path (src.map (·.text)) 0).mapError (LocatedMessage.locate siteOf (some path))
      pure (lookup.map fun text => {header with text})
      else pure #[header]
    have : pos+1 ≤ stop := (FamilyBody.seek_bounds ..).1
    have progress : pos < stop := by omega
    return ⟨stop,⟨progress,h⟩,intro_ ++ data,index⟩
  else failAt owner site "S_SYNTAX" "expected a static declaration"

end Vive.Surface.Frame.CodeProjection
