-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteMap
import Vive.Core.Result.Location
import Vive.Core.Syntax.Map
import Vive.Source.FrameSource
import Vive.Source.Signature.Labels
import Vive.Source.Ambient
import Vive.Source.Headers.CoreBody
import Vive.Source.Headers.Dimensions
import Vive.Source.NumericTables
import Vive.Surface.Frame.CodeColumns
import Vive.Surface.Frame.Family.LiteralTable
import Vive.Surface.Frame.Family.Arithmetic
import Vive.Surface.Frame.Interface
import Vive.Source.Headers.Nominal
import Vive.Surface.Frame.VariantCodes

/-! Bind a module's declarations in source order before elaborating
    bodies. The lexical scope changes at each header. The body pass
    uses two caches keyed by the original header line number. -/
namespace Vive.Source.Headers
open Bodies (logicalHead isPlaceDeclaration isNamespace namespacePrefix)
open Surface hiding Cursor
open Rows (Cursor Row)

structure Context extends HeaderBindings where
  file : Option String
  exportedOnly : Bool
  locate : Line → Line
  hidden : Std.HashSet Nat
  imported : Frame.Codes := {}

def Context.path (ctx : Context) := ctx.file.getD "<source>"

def Context.line (ctx : Context) (r : Row) : Line := ⟨r.number,visibleHeader (lineTokens r.slice),ctx.file,1⟩

structure Settings where
  codeNames : List Frame.CodeSelection := []
  columnTypes : Frame.ColumnTypes := {}
  defaults : Frame.PlaceTypes := {}
  qualifier : String := ""
  arithmeticHere : Bool := false

structure Scope extends Settings where
  parents : List Settings := []
  physicalBody : Bool := false
  privateTables : Frame.Tables := {}
  privateCases : Frame.Codes := {}
  codes : Frame.Codes := {}
  shapes : Frame.RecordShapes := {}
  tables : Frame.Tables := {}
  calls : Frame.Callables := {}
  signatures : Frame.Logical.Signatures := {}
  arithmetic : ArithmeticMode := .checked

inductive Entry where
  | skip
  | logical (h : Frame.Logical.Header)
  | group (stop : Cursor) (ds : Array Declaration)

structure State where
  scope : Scope := {}
  headers : Bodies.Headers := {}
  inferred : List Nat := []
  interfaces : Bodies.Interfaces := {}

def Context.initial (ctx : Context) : State := {scope := {defaults := {groups := (ctx.inputs?.map (·.reader)).getD {}}}}

def State.register (s : State) (r : Row) : Entry → State × Rows.Extent
  | .skip => (s,{})
  | .logical h =>
    let inferred := if h.needsResultType then r.number :: s.inferred else s.inferred
    ({s with headers := s.headers.insert r.number h,inferred},{})
  | .group stop ds =>
    ({s with interfaces := s.interfaces.insert r.number (stop.number,⟨stop.byte⟩,ds)},r.after.extent stop)

/-- The same record fields are visible through source and archived headers.
    An opaque anchored record still carries its type and loan origin. -/
def importShape (shapes : Surface.Frame.RecordShapes) (d : Declaration) :
    Except String Surface.Frame.RecordShapes := do
  let (_,_,words) := recordModifiers d.words
  if d.isPrivate || words.head? == some "resource" then
    if let kind :: raw :: fields := words then
      if kind == "record" || kind == "resource" then
        let members := recordMembers fields
        let shapes ← shapes.importOpaque raw members
        if let some peer := members.peer then
          return {shapes with peerLayouts := (peer,d) :: shapes.peerLayouts}
        return shapes
    return shapes
  return shapes.declare d

private def Scope.catalogSite (s : Scope) (name : String) (line : Nat) :=
  {s with calls.tables.sites := s.calls.tables.sites.insert name line}

def Context.codes (ctx : Context) (s : Scope) (d : Declaration) : Except String (Scope × Array Declaration) := do
  let s := s.catalogSite d.header.words[1]! d.header.number
  let d ← Frame.CodeColumns.qualify d ctx.locate
  let resolve := fun n => ctx.types.getD n n
  let d := {d with header := LocalNames.nameCodes resolve d.header,
                   sourceName? := d.header.words[1]?}
  let (codes,group) ← Frame.CodeColumns.declare (if d.exported then s.codes else s.privateCases) d ctx.types.bindings
  let mut tables := if d.exported then s.tables else s.privateTables
  for (n,kind) in ← Frame.CodeColumns.tables d ctx.locate do tables := tables.insert n kind
  let next := if d.exported then {s with codes,tables} else {s with privateCases := codes,privateTables := tables}
  return (next,#[← Frame.CodeColumns.header group d ctx.locate])

/-- One declaration reader supplies the lexical name and physical header,
    whether the members follow the name or occupy indented rows. -/
def productHead (row : Substring) : Bool :=
  let r := (RowHead.after? row "pub").getD row
  let r := (RowHead.after? r "private").getD r
  let r := (RowHead.after? r "mobile").getD r
  ("packed" :: "sealed" :: Frame.TypeNames.dataKinds).any (fun kind => RowHead.begins r [kind])

def indentedHead (row : Substring) :=
  staticTable row || Frame.Interface.starts row || productHead row

def Context.variant (ctx : Context) (s : Scope) (decl : Declaration) : Scope := Id.run do
  let d := ctx.types.declaration decl
  let s := {s with calls := s.calls.withType d}
  if d.isPrivate then
    if ctx.exportedOnly then return s
    return {s with privateCases := s.privateCases.includeVariant d.header}
  return {s with codes := s.codes.includeVariant d.header, shapes := s.shapes.declare d}

def Context.indented (ctx : Context) (s : Scope) (text : String) (first : Nat) :
    Except String (Scope × Array Declaration) := do
  let row := (({} : Cursor).row text).slice
  if staticTable row then
    let d ← Frame.LiteralTable.read ctx.file text first
    let source := d.header.words[2]!
    let s := s.catalogSite source first
    let name := ctx.types.getD source source
    let d := {d with header := {d.header with content := .text ["static","table",name]}}
    if s.codes.staticTables.contains name || s.privateCases.staticTables.contains name then
      failAt ctx.path (Site.atPosition first 1) "S_SYNTAX" s!"duplicate static table '{name}'"
    let next := if d.exported then {s with codes := s.codes.includeTable d}
      else {s with privateCases := s.privateCases.includeTable d}
    return (next,#[d])
  let ds ← if Frame.Interface.starts row then
      Frame.Interface.indented ctx.file text first ⟨s.signatures, s.defaults⟩ ctx.typeName?
    else
      let codes := {s.codes with
        inheritedRows? := fun n => s.privateCases.namedRows? n <|> ctx.imported.namedRows? n
        indirect := some fun n => s.privateCases.group? n <|> ctx.imported.group? n}
      pure #[← indentedProduct ctx.file text first s.defaults.defaultType (Frame.Logical.CodeScope.withTypes codes ctx.types)
        (route? := ctx.typeName?)]
  if Frame.variantHead row then return (ctx.variant s ds[0]!, ds.map ctx.types.declaration)
  let ds := ds.map ctx.types.declaration
  let mut calls := s.calls
  let mut shapes := s.shapes
  for d in ds do
    calls := (calls.withType d).withImplementation d ctx.sites
    if let some p := d.procedure then
      let (name,c) ← Frame.Callable.ofProcedure d.header p
      calls := calls.declare name c ctx.exportedOnly
    shapes ← importShape shapes d
  return ({s with calls,shapes},ds)

def Context.tokens (ctx : Context) (r : Row) : Except String (Array Token) := do
  let ts ← lex ctx.path r.slice.toString r.number
  return if ctx.types.isEmpty then ts else dimensionTokens ctx.types ts

def checkAssemblyHeader (ts : Array Token) (h : Frame.Logical.Header) : Except String Unit := do
  let d := h.declaration
  let proc := d.procedure.get!
  unless h.expression.isEmpty && !Frame.Logical.hasBodyMarker ts && !proc.cold && proc.frame.logical.isSome do
    d.header.problem "expected a named assembly signature"
  unless h.failure.isEmpty do d.header.problem "assembly refusal must preserve inputs"
  for p in h.inputs do
    if !p.mode.isEmpty && p.mode != "edit" then d.header.problem "assembly inputs are retained on both exits"

/-- Keep the typed header for callers and supply its frame to the physical assembly reader. -/
def assemblyHeader (ts : Array Token) (h : Frame.Logical.Header) : Except String Frame.Logical.Header := do
  checkAssemblyHeader ts h
  let d := h.declaration
  let header := {d.header with content := .text (["private","asm"] ++ d.words)}
  return {h with instructions := true, declaration := {d with header}}

def assemblyPrefix (ts : Array Token) :=
  ts[0]?.any (·.text == "asm")

/-- Braces can enclose an effect set or an inline static expression. -/
def checkLineHeader (path : String) (tokens : Array Token) : Except String Unit := do
  if let some t := tokens[tokens.size-2]? then
    if t.text == "=>" then failAt path t.toSite "S_SYNTAX" "expected an expression after '=>'"
  let some i := tokens.findIdx? (·.text == "{") | return ()
  if tokens[i-1]!.text == "!" then return ()
  if (Frame.Logical.bodyMarker? tokens).any (· < i) then return ()
  failAt path tokens[i]!.toSite "S_SYNTAX"
    "indent the procedure body without braces or semicolons"

def CoreBody.header (b : CoreBody) (ts : Array Token) :=
  (ts.extract 0 b.first).push ts.back!

def CoreBody.bind (b : CoreBody) (h : Frame.Logical.Header) : Except String Frame.Logical.Header := do
  let d := h.declaration
  let frame := d.procedure.get!.frame
  let some roles := frame.logical | d.header.problem "a Core binding needs a role signature"
  let h := {h with instructions := true}
  let anonymous := roles.success.contains Frame.anonymousResult
  if anonymous && b.result?.isNone then
    d.header.problem "name the anonymous result inside the body with '= core(name)'"
  if !anonymous && b.result?.isSome then d.header.problem "use '= core' for named places"
  let localName ← b.result?.mapM fun t => SourceSlots.identifier t.text
  if localName.isNone && roles.inputPaths?.isNone then return h
  let labels := inputLabels frame.logical
  let labels := localName.elim labels (labels.insert Frame.anonymousResult)
  let d := d.writeFrame (frame.relabel fun n => labels.getD n n)
  return {h with declaration := {d with sourceSlots := labels.toList.map Prod.swap}}

def Context.header (ctx : Context) (s : Scope) (r : Row) := do
  let tokens ← ctx.tokens r
  checkLineHeader ctx.path tokens
  let assembly := assemblyPrefix tokens
  let core := coreBody? tokens
  let input := if assembly then #[tokens[0]!.toSite.token "fn"] ++ tokens.extract 2 tokens.size
    else core.elim tokens (·.header tokens)
  let h ← Frame.Logical.parseTokens ctx.path ctx.file input s.signatures s.defaults s.qualifier #[] ctx.typeName?
  if assembly then assemblyHeader input h else core.elim (pure h) (·.bind h)

def Context.hiddenName? (ctx : Context) (r : Row) : Except String (Option String) := do
  unless ctx.exportedOnly && Bodies.privateHead r.slice do return none
  let tokens ← Surface.lex ctx.path r.slice.toString r.number
  if (coreBody? tokens).isSome || (Frame.Logical.siblingAt? tokens (Frame.Logical.argumentStart tokens)).isSome then return none
  return some tokens[1]!.text

def Context.logical (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Entry) := do
  if let some name ← ctx.hiddenName? r then
    return ({s with calls := s.calls.hide (s.qualifier ++ name) (ctx.line r)},.skip)
  let h ← ctx.header s r
  let h := {h with
    declaration := ctx.types.declaration h.declaration h.resolved
    codeNames := s.codeNames, arithmetic := s.arithmetic, qualifier := s.qualifier}
  let labels := h.declaration.publicLabels
  let (name,callable) ← Frame.Callable.ofProcedure labels.header labels.procedure.get!
  let calls := s.calls.declare name callable ctx.exportedOnly h.declaration.peer?
  return ({s with calls,physicalBody := h.instructions},if ctx.exportedOnly then .skip else .logical h)

def addTable (tables : Frame.Tables) : List String → Frame.Tables
  | ["table",n,ty] => tables.insert n (NumericTables.kind ty)
  | ["table",n,_,"offsets",offsets,_] => (tables.insert n (.rows offsets)).insert offsets .word
  | _ => tables

private def Scope.tableSite (s : Scope) (d : Declaration) : Scope :=
  let sites := Id.run do
    let "table" :: name :: tail := d.words | return s.calls.tables.sites
    let sites := s.calls.tables.sites.insert name d.header.number
    if let [_,"offsets",offsets,_] := tail then return sites.insert offsets d.header.number
    return sites
  {s with calls.tables.sites := sites}

def Context.ordinary (ctx : Context) (s : Scope) (r : Row) : Except String Scope := do
  let slice := r.slice
  let starts := RowHead.begins slice
  if starts ["import","proc"] then
    let ["import","proc",name] := lineTokens slice | throw "expected import proc NAME"
    return {s with calls.bindings := s.calls.bindings.insert name}
  if isNamespace slice then
    let qualifier := s.qualifier ++ (← namespacePrefix ctx.path r.number slice)
    return {s with qualifier, defaults := s.defaults.enter, arithmeticHere := false, parents := s.toSettings :: s.parents}
  if Bodies.isNamespaceEnd slice then
    unless ctx.sites[r.number-1]?.any (·.scopeMarker) do
      failAt ctx.path (.atPosition r.number 1) "S_SYNTAX" "dedent to end a namespace"
    let parent :: parents := s.parents
      | throw "unexpected namespace dedent"
    let settings := {parent with defaults.groups := s.defaults.groups}
    return {s with toSettings := settings, parents}
  if starts ["arithmetic"] then
    let some arithmetic := Frame.arithmeticMode? slice
      | failAt ctx.path (.atPosition r.number 1) "S_SYNTAX" "expected arithmetic checked, wrapping or trap, optionally followed by ambient"
    if ctx.sites[r.number-1]?.any (·.scopeMarker) then return {s with arithmetic}
    if s.arithmeticHere then
      failAt ctx.path (.atPosition r.number 1) "S_SYNTAX" "duplicate arithmetic policy. Use a namespace block to change it."
    return {s with arithmetic, arithmeticHere := true}
  if LocalNames.starts slice then
    return {s with calls.methods := ← LocalNames.select (ctx.line r) s.calls.methods}
  if starts ["pub","table"] || (starts ["table"] && !ctx.exportedOnly) then
    let d : Declaration := {header := ctx.line r}
    let s := s.tableSite d
    return if d.isPrivate then {s with privateTables := addTable s.privateTables d.words}
           else {s with tables := addTable s.tables d.words}
  if isPlaceDeclaration slice then
    let (defaults,_) ← Pass.finish (Frame.Logical.placeDefaults s.defaults)
      {path := ctx.path,tokens := ← ctx.tokens r,typeName? := ctx.typeName?}
    return {s with defaults}
  if Frame.ColumnTypes.starts slice then
    return {s with columnTypes := ← Frame.ColumnTypes.read (ctx.line r)}
  if Bodies.isCodeSelection slice then
    let names ← Frame.Logical.CodeScope.fileNames ctx.path (← ctx.tokens r)
    return {s with codeNames := names}
  if Bodies.isSignatureDeclaration slice then
    let headers ← Frame.Logical.scopedSignature ⟨s.signatures,s.defaults⟩ ctx.path (← ctx.tokens r) ctx.types.resolve ctx.typeName?
    return {s with signatures := headers.signatures, defaults := headers.defaults}
  if starts Bodies.ambientWords then
    let header := ctx.line r
    let "private" :: "ambient" :: "fn" :: name :: "=" :: spelling :: expr := header.words |
      header.problem "expected ambient fn NAME = OPERATION"
    let op ← (Ambient.operation spelling expr).mapError fun msg => s!"{ctx.path}:{r.number}: {msg}"
    let frame ← Signature.parse (← Ambient.signature op)
    let frame := {frame with logical := some {success := op.outputNames}}
    let (n,c) ← Frame.Callable.ofProcedure header ⟨name,frame,false⟩
    return {s with calls := s.calls.declare n c ctx.exportedOnly}
  if procHeads.any starts || [["extern"],["pub","extern"],
      ["method"],["pub","method"],["asm","proc"]].any starts then
    let header := ctx.line r
    let proc ← Declaration.parseProcedure {header}
    let d := ctx.types.declaration {header,procedure := some proc}
    let (n,c) ← Frame.Callable.ofProcedure header d.procedure.get!
    return {s with calls := s.calls.declare n c ctx.exportedOnly, physicalBody := procedureRow false slice}
  return s

def mapHead (row : Substring) := RowHead.begins (catalogHead row) ["map"]

/-- Publish the generated loop's slots for ordinary calls, queries and imports. -/
def Context.mapping (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Array Declaration) := do
  let d : Declaration := {header := ctx.line r}
  let h ← Core.problemAt d.header.location (Core.Syntax.MapHeader.parse d.words.tail)
  let spec ← Core.problemAt d.header.location (h.spec d.isPrivate)
  let p := spec.declaration h.name ctx.path d.header.location d.isPrivate
  let entry := p.args.map fun x => Field.slot {
    name := x.name, type := some x.ty.spelling, live := x.live,
    mode := if !x.live then .place else if x.ty == .mutbytes then .edit else .read}
  let frame : Signature := {entry,ok := ⟨true,["out"]⟩,err := ⟨true,[]⟩,spawn? := h.spawn?}
  let calls := s.calls.declare p.name {modulePath := ctx.file,origin := d.header,typeParams := [],frame} ctx.exportedOnly
  return ({s with calls},#[{d with procedure := some ⟨p.name,frame,false⟩}])

def numericTableHead (row : Substring) : Bool :=
  RowHead.begins (catalogHead row) ["table"] && NumericTables.starts (catalogWords row)

def Context.numeric (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Array Declaration) := do
  let d ← NumericTables.header r (ctx.line r)
  let d := {d with body := s.columnTypes.annotate d.body}
  let s := s.tableSite d
  let tables ← NumericTables.declare (if d.isPrivate then s.privateTables else s.tables) d
  let next := if d.isPrivate then {s with privateTables := tables} else {s with tables}
  return (next,#[d])

/-- A physical provider puts its target before the entry/exit clauses.
    A typed provider binds its target after the signature. -/
def providerFrame (row : Substring) : Bool :=
  RowHead.begins ((RowHead.after? row "pub").getD row) ["extern"] &&
    ((lineTokens row).dropWhile (fun w => w != "fn" && w != "proc") matches "proc" :: _ :: "=" :: _)

def Context.plan (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Entry) := do
  let slice := r.slice
  if s.physicalBody then return ({s with physicalBody := procedureRow true slice},.skip)
  if slice.front.isWhitespace || slice.front == '#' || ctx.hidden.contains r.number then return (s,.skip)
  if mapHead slice then
    let (next,ds) ← ctx.mapping s r
    return (next,.group r.after ds)
  if numericTableHead slice then
    let (next,ds) ← ctx.numeric s r
    return (next,.group (NumericTables.stop slice.str r.after) ds)
  if codesHead slice then
    let (stop,d) ← codeDeclaration slice.str r.after ⟨r.number,catalogWords slice,ctx.file,1⟩
    let (next,ds) ← ctx.codes s {d with exported := RowHead.begins slice ["pub"], body := s.columnTypes.annotate d.body}
    return (next,.group stop ds)
  if indentedHead slice then
    let stop := Rows.endIndented slice.str r.after
    let (next,ds) ← ctx.indented s (slice.str.extract slice.startPos ⟨stop.byte⟩) r.number
    return (next,.group stop ds)
  if logicalHead slice && !providerFrame slice then ctx.logical s r
  else return (← ctx.ordinary s r,.skip)

def Context.step (ctx : Context) (r : Row) (s : State) : Except String (State × Rows.Extent) := do
  let ⟨scope,headers,inferred,interfaces⟩ := s
  let (scope,entry) ← ctx.plan scope r
  return ({scope,headers,inferred,interfaces} : State).register r entry

end Vive.Source.Headers
