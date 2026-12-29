-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteMap
import Vive.Core.Result.Location
import Vive.Core.Syntax.Map
import Vive.Source.FrameSource
import Vive.Source.Procedure
import Vive.Source.Ambient
import Vive.Source.Headers.CoreBody
import Vive.Source.Rows.Physical
import Vive.Source.Headers.Dimensions
import Vive.Source.NumericTables
import Vive.Surface.Frame.CodeColumns
import Vive.Surface.Frame.Family.Columns
import Vive.Surface.Frame.Family.LiteralTable
import Vive.Surface.Frame.Family.Arithmetic
import Vive.Surface.Frame.Interface
import Vive.Source.Headers.Nominal
import Vive.Surface.Frame.VariantCodes

/-! Bind a module's declarations in source order before elaborating
    bodies. The lexical scope changes at each header. The body pass
    uses two caches keyed by the original header line number. -/
namespace Vive.Source.Headers
open Bodies (isPlaceDeclaration isNamespace namespacePrefix)
open Surface hiding Cursor
open Rows (Cursor Row)

structure Context extends HeaderBindings where
  file : Option String
  exportedOnly : Bool
  locate : Line → Line
  imported : Frame.Codes := {}

def Context.path (ctx : Context) := ctx.file.getD "<source>"

def Context.line (ctx : Context) (r : Row) : Line := ⟨r.number,visibleHeader (lineTokens r.slice),ctx.file,1⟩

structure Settings where
  defaults : Frame.PlaceTypes := {}
  qualifier : String := ""
  arithmetic : ArithmeticMode := .checked
  arithmeticHere : Bool := false

structure Scope extends Settings where
  parents : List Settings := []
  physicalBody : Bool := false
  procedures : Bodies.Procedures := {}
  frames : Frontend.Layouts.Registry := {}
  privateTables : Frame.Tables := {}
  privateCases : Frame.Codes := {}
  codes : Frame.Codes := {}
  shapes : Frame.RecordShapes := {}
  tables : Frame.Tables := {}
  calls : Frame.Callables := {}
  signatures : Frame.Logical.Signatures := {}
  implementations : Array ImplementationSite := #[]

inductive Entry where
  | skip
  | hidden (trailing : Nat)
  | logical (h : Frame.Logical.Header)
  | group (stop : Cursor) (ds : Array Declaration)
  | continued (trailing : Nat)

structure State where
  scope : Scope := {}
  headers : Bodies.Headers := {}
  inferred : List Nat := []
  interfaces : Bodies.Interfaces := {}

def Context.initial (ctx : Context) : State :=
  let defaults : Frame.PlaceTypes := {groups := (ctx.inputs?.map (·.reader)).getD {},issuer? := ctx.issuer? none ctx.path,lexical? := ctx.typeName?,nominals := ctx.types.bindings}
  {scope := {defaults}}

def State.register (s : State) (r : Row) : Entry → State × Rows.Extent
  | .skip => (s,{})
  | .continued n => (s,r.headerSkip n)
  | .hidden n => (s,r.declarationSkip n s.scope.physicalBody)
  | .logical h =>
    let inferred := if h.needsResultType then r.number :: s.inferred else s.inferred
    ({s with headers := s.headers.insert r.number h,inferred},r.declarationSkip h.trailing h.instructions h.bodyRange?)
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

def Products.resolved (p : Products) := p.calls.bindAliases.aliasShapes p.shapes

def Products.index (p : Products) : ProductIndex := {shapes := p.resolved, headers := .pure p}

def Products.read (p : Products) (path : String) (rows : LocalNames.Members) (types : Frame.TypeNames) (codes : Frame.Codes)
    (image : Option Frame.Expansion) (issued : Issued) (local_ := false)
    (selected? : Option Rows.HeaderRow := none) (offset := 0) : Products :=
  let providers := fun file => (codes.declaration? file).elim types fun ns => (ns.nominals : Frame.TypeNames)
  let books := fun file => (codes.declaration? file).elim codes codes.inDefinition
  let bindings : HeaderBindings := {types,issued,offset,providers,books}
  let b := image.elim bindings bindings.expanded
  let dimension := Frame.Dimension.declared codes (fun _ name => some name)
  let route := {b.typeName?.getD dimension with counts := dimension.counts}
  let add := fun (acc : Products) (r : Rows.HeaderRow) => Id.run do
    let (_,_,kind :: _) := recordModifiers (nominalHeader (lineTokens r.slice)).2 | return acc
    unless ["record","type","resource","host","packed"].contains kind do return acc
    let source := r.slice.str
    let text := source.extract r.slice.startPos ⟨(Rows.bodyEnd source r.after (Rows.nesting r.slice 0)).byte⟩
    let .ok d := indentedProduct path text r.number {defaultType := some "vacant"} codes
      (route? := some route) (spread? := b.spread? (some path)) | return acc
    let d := types.declaration d
    let shapes := if local_ then acc.shapes.declare d else (importShape acc.shapes d).toOption.getD acc.shapes
    return {shapes,calls := acc.calls.withType d}
  match selected? with
  | some r => add p r
  | none => rows.foldl (fun acc (_,_,row) => add acc row) p

private def Context.catalogKey (ctx : Context) (n : String) := ctx.catalogNames.codes.getD n n

private def Context.catalogMember? (ctx : Context) (s : Scope) (keys : Symbols)
    (lookup : Frame.Codes → String → Option α) (name : String) : Option α :=
  let id := keys.getD name name
  lookup s.codes id <|> lookup s.privateCases id <|> lookup ctx.imported name

/-- Header-only queries must see the same family as a linked body. -/
private def Context.freshFamily (ctx : Context) (s : Scope) (d : Declaration) : Except String Unit := do
  if let some f := d.codeFamily? then
    let id := ctx.catalogKey f.name
    if s.codes.direct.contains id || s.privateCases.direct.contains id then
      failAt ctx.path (Site.atPosition d.header.number d.header.column) "S_SYNTAX" f.conflict

def Context.codes (ctx : Context) (s : Scope) (d : Declaration) : Except String (Scope × Array Declaration) := do
  let d ← Frame.CodeColumns.qualify d ctx.locate
  ctx.freshFamily s d
  let d := {d with header := LocalNames.nameCodes ctx.catalogKey d.header,
                   sourceName? := d.header.words[1]?}
  let (codes,group) ← Frame.CodeColumns.declare (if d.exported then s.codes else s.privateCases) d ctx.catalogNames.codes
  if group.attributes.isSome then
    let _ ← group.columns.get.val.tryCatch fun _ => Frame.CodeColumns.columns d ctx.locate
  let next := if d.exported then {s with codes} else {s with privateCases := codes}
  return (next,#[← Frame.CodeColumns.header group d ctx.locate])

def Context.catalog (ctx : Context) (s : Scope) (r : Row) (stop : Cursor) (d : Declaration) :
    Except String (Scope × Array Declaration) := do
  if d.header.words[1]?.any (·.contains '-') &&
      !(RowHead.after? (RowHead.bare r.slice) "codes").any (·.front == '`') then
    Frame.invalidCodeRow d.header "expected a code family name in backticks when it contains a hyphen"
  let home := ctx.file.elim ctx.imported ctx.books
  let scope := {ctx.imported with
    issued := .pure ctx.issued
    indirect := some fun n => ctx.catalogMember? s ctx.catalogNames.codes Frame.Codes.group? n <|> home.group? n}
  ctx.codes s (← Frame.FamilyColumns.read scope ctx.sites r stop d)

/-- One declaration reader supplies the lexical name and physical header,
    whether the members follow the name or occupy indented rows. -/
def productHead (row : Substring) : Bool :=
  let r := RowHead.bare row
  let r := (RowHead.after? r "private").getD r
  let r := (RowHead.after? r "mobile").getD r
  RowHead.anyWord r ("packed" :: "sealed" :: Frame.TypeNames.dataKinds)

/-- Built-in storage atoms need no lexical type scope. Keep their
    original frame rows available to the physical file reader. -/
def scopedFields (header : List String) :=
  (header.drop 2).any fun w =>
    (annotation? w).any fun (_,ty) =>
      !ty.isEmpty && ty != "vacant" && (Core.TypeExpr.builtinAtom ty).isNone

def layoutHeader? (bare : Substring) : Option (List String) :=
  if (RowHead.after? bare "frame").isSome then some (lineTokens bare) else none

def indentedHead (row : Substring) :=
  match layoutHeader? (RowHead.bare row) with
  | some ws => scopedFields ws
  | none => staticTable row || Frame.Interface.starts row || productHead row

def Context.variant (ctx : Context) (s : Scope) (decl : Declaration) : Except String Scope := do
  let d := ctx.types.declaration decl
  ctx.freshFamily s decl
  let s := {s with calls := s.calls.withType d}
  let add := fun (codes : Frame.Codes) => codes.includeVariant decl.header ctx.catalogKey
  if d.isPrivate then
    if ctx.exportedOnly then return s
    return {s with privateCases := add s.privateCases}
  return {s with codes := add s.codes, shapes := s.shapes.declare d}

/-- Header continuation keeps a token's permissions on its own physical row. -/
def Context.authored (ctx : Context) (ts : Array Token) :=
  if ctx.sites.isEmpty then ts else ts.map fun t =>
    if ctx.sites[t.line-1]?.all (·.lexical t) then t else {t with lexical := false}

@[inline] def Context.prepareTokens (ctx : Context) (input : Array Token) :=
  let ts := ctx.authored input
  if ctx.types.isEmpty then ts else dimensionTokens ctx.types ts

/-- Keep the declaration with the grant, not with the caller's local alias. -/
def Context.frameScope (ctx : Context) (s : Scope) (frames : Frontend.Layouts.Registry) (d : Declaration) : Scope :=
  let next := {s with frames}
  match frames.rev with
  | f :: _ => if f.exposed.isEmpty then next else
    {next with calls.frameOrigins := s.calls.frameOrigins.insert (ctx.types.getD f.name f.name) d.header}
  | [] => next

def Context.indented (ctx : Context) (s : Scope) (text : String) (first : Nat) :
    Except String (Scope × Array Declaration) := do
  let row := (({} : Cursor).row text).slice
  if RowHead.begins (RowHead.bare row) ["frame"] then
    let r := Row.mk first row
    let line ← layoutHeader ctx.typeName? r (ctx.line r)
    let slot := Frame.TypeNames.mapSlot fun ty => if ty == "vacant" then ty else ctx.types.annotation ty
    let (_,d) := codeBody text r.after (Blocks.declaration {line with content := .text (line.words.map slot)})
    return (ctx.frameScope s (← Frontend.Layouts.schema (ctx.file.getD "") s.frames d) d,#[d])
  if staticTable row then
    let owner? := Frame.ownerAt? ctx.sites
    let definition? := fun t => (owner? t).bind fun issuer => ctx.imported.declaration? issuer.file
    let indirect := some (ctx.catalogMember? s ctx.catalogNames.codes Frame.Codes.group?)
    let scope := {ctx.imported with owner?, definition?, indirect, issued := .pure ctx.issued}
    let d ← Frame.LiteralTable.read ctx.file text first (fun n => ctx.catalogNames.tables.getD n n) scope
    let name := d.header.words[2]!
    if s.codes.staticTables.contains name || s.privateCases.staticTables.contains name then
      failAt ctx.path (Site.atPosition first 1) "S_SYNTAX" s!"duplicate static table '{name}'"
    let next := if d.exported then {s with codes := s.codes.includeTable d}
      else {s with privateCases := s.privateCases.includeTable d}
    return (next,#[d])
  let ds ← if Frame.Interface.starts row then
      let tokens := ctx.prepareTokens (← lex ctx.path text first)
      Frame.Interface.indented ctx.file tokens ⟨s.signatures, s.defaults⟩ ctx.typeName?
    else
      let codes := {s.codes with
        inheritedRows? := ctx.catalogMember? s ctx.catalogNames.tables Frame.Codes.namedRows?
        indirect := some (ctx.catalogMember? s ctx.catalogNames.codes Frame.Codes.group?)}
      let d ← indentedProduct ctx.file text first s.defaults codes
        (route? := ctx.typeName?) (spread? := ctx.spread? ctx.file)
      pure #[d]
  if Frame.variantHead row then return (← ctx.variant s ds[0]!, ds.map ctx.types.declaration)
  let ds := ds.map fun raw =>
    let d := ctx.types.declaration raw
    let template := ctx.sites[d.header.number-1]?.bind (·.file)
    if template.isNone || template == ctx.localFamilyFile then d else {d with localHeader? := none}
  let mut calls := s.calls
  let mut shapes := s.shapes
  for d in ds do
    calls := (calls.withType d).withImplementation d ctx.sites
    if let some p := d.procedure then
      let (name,c) ← Frame.Callable.ofProcedure d.header p
      calls := calls.declare name c ctx.exportedOnly
    shapes ← importShape shapes d
  return ({s with calls,shapes},ds)

def Context.spelling (ctx : Context) (r : Row) : Except String (Array Token) := do
  let first ← lex ctx.path r.slice.toString r.number
  Rows.continued ctx.path r first

def Context.tokens (ctx : Context) (r : Row) : Except String (Array Token) := do
  return ctx.prepareTokens (← ctx.spelling r)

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
  let d := {d with header := {d.header with content := .text (d.header.words ++ ["=","core"])}}
  let h := {h with instructions := true, declaration := d}
  let anonymous := roles.success.contains Frame.anonymousResult
  if anonymous && b.result?.isNone then
    d.header.problem "name the anonymous result inside the body with '= core(name)'"
  if !anonymous && b.result?.isSome then d.header.problem "use '= core' for named places"
  let localName ← b.result?.mapM fun t => do
    let (name,_) ← Pass.finish (Frame.bindingName false) {path := d.header.file.getD "",tokens := #[t]}
    return SourceSlots.operandName name.text
  let aliases := frame.protectedSlots
  if aliases.isEmpty && localName.isNone && roles.inputPaths?.isNone then return h
  let labels := (inputNames frame.logical SourceSlots.operandName).insertMany aliases
  let labels := localName.elim labels (labels.insert Frame.anonymousResult)
  let d := d.withFrame (frame.relabel fun n => labels.getD n n)
  return {h with declaration := {d with sourceSlots := labels.toList.map Prod.swap}}

def Context.tokenHeader (ctx : Context) (s : Scope) (r : Row) (tokens : Array Token) := do
  checkLineHeader ctx.path tokens
  let assembly := assemblyPrefix tokens
  let core := coreBody? tokens
  let input := if assembly then #[tokens[0]!.toSite.token "fn"] ++ tokens.extract 2 tokens.size
    else core.elim tokens (·.header tokens)
  let h ← Frame.Logical.parseTokens ctx.path ctx.file input s.signatures s.defaults s.qualifier #[] ctx.typeName?
  let trailing := tokens.back!.line - r.number
  let bodyRange? := if ctx.exportedOnly || assembly || core.isSome || !h.expression.isEmpty then none else
    some (Rows.BodyRange.capture (r.through trailing))
  let h := {h with trailing,bodyRange?}
  if assembly then assemblyHeader input h else core.elim (pure h) (·.bind h)

def Context.header (ctx : Context) (s : Scope) (r : Row) := do
  ctx.tokenHeader s r (← ctx.tokens r)

def Context.hiddenName? (ctx : Context) (r : Row) : Except String (Option (String × Nat)) := do
  unless ctx.exportedOnly && Bodies.privateHead r.slice do return none
  let (tokens,stop) ← Rows.tokens ctx.path r
  if (coreBody? tokens).isSome || (Frame.Logical.siblingAt? tokens (Frame.Logical.argumentStart tokens)).isSome then return none
  return some (tokens[1]!.text,stop.number - r.number)

private def Scope.publish (s : Scope) (name : String) (callable : Frame.Callable)
    (exportedOnly : Bool) (h : Frame.Logical.Header) : Scope :=
  {s with calls := s.calls.declare name {callable with binders := h.binders, qualifier := h.qualifier} exportedOnly h.declaration.peer?,physicalBody := h.instructions}

@[inline] def Context.worker (ctx : Context) (s : Scope) (r : Row)
    (read : Unit → Except String Frame.Logical.Header) : Except String (Scope × Entry) := do
  if let some (name,trailing) ← ctx.hiddenName? r then
    return ({s with calls := s.calls.hide (s.qualifier ++ name) (ctx.line r)},.hidden trailing)
  let h ← read ()
  let h := {h with
    declaration := ctx.types.declaration h.declaration h.resolved
    arithmetic := s.arithmetic, qualifier := s.qualifier}
  let labels := h.declaration.publicLabels
  let (name,callable) ← Frame.Callable.ofProcedure labels.header labels.procedure.get!
  let callable := {callable with frame := callable.frame.bindFrames ctx.types.bindings}
  return (s.publish name callable ctx.exportedOnly h,if ctx.exportedOnly then .hidden h.trailing else .logical h)

def Context.logical (ctx : Context) (s : Scope) (r : Row) :=
  ctx.worker s r fun _ => ctx.header s r

def Context.signature (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Nat) := do
  let ts ← ctx.tokens r
  let hdr ← Frame.Logical.scopedSignature ⟨s.signatures,s.defaults⟩ ctx.path ts (ctx.toHeaderBindings.roleTypes s.calls.knowsType)
  return ({s with signatures := hdr.signatures,defaults := hdr.defaults}, ts.back!.line-r.number)

/-- A binding writes type arguments directly after the operation name. -/
def annotatedBinding (row : Substring) :=
  (RowHead.after? row "bind").any (Frame.TypeNames.hasSlotNotation · false)

/-- Carry slot notation into the body reader without changing the header words. -/
def Scope.annotateSlots (s : Scope) (used : Bool) : Scope :=
  if !used || s.calls.nominals.annotatedSlots then s else
    let nominals := {s.calls.nominals with annotatedSlots := true}
    {s with calls := {s.calls with nominals}}

def Context.ordinary (ctx : Context) (s : Scope) (r : Row) : Except String Scope := do
  let slice := r.slice
  let starts := RowHead.begins slice
  if starts ["import","proc"] then
    let line := ctx.line r
    let ["import","proc",name] := line.words | line.problem "expected import proc NAME"
    return {s with calls.bindings := s.calls.bindings.insert name line}
  if isNamespace slice then
    let qualifier := s.qualifier ++ (← namespacePrefix ctx.path r.number slice)
    let group := Frame.GroupBoundary.at ctx.sites r.number
    let defaults ← ctx.toHeaderBindings.enter group s.defaults ctx.path
    return {s with qualifier,defaults,arithmetic := group.mode s.arithmetic,arithmeticHere := false,parents := s.toSettings :: s.parents}
  if Bodies.isNamespaceEnd slice then
    unless (Frame.GroupBoundary.at ctx.sites r.number).closes do
      failAt ctx.path (.atPosition r.number 1) "S_SYNTAX" "dedent to end a namespace"
    let parent :: parents := s.parents
      | throw "unexpected namespace dedent"
    let settings := {parent with defaults.groups := s.defaults.groups}
    return {s with toSettings := settings, parents}
  if starts ["arithmetic"] then
    let some arithmetic := Frame.arithmeticMode? slice
      | failAt ctx.path (.atPosition r.number 1) "S_SYNTAX" "expected arithmetic checked, wrapping or trap, optionally followed by ambient"
    if s.arithmeticHere then
      failAt ctx.path (.atPosition r.number 1) "S_SYNTAX" "duplicate arithmetic policy. Use a namespace block to change it."
    return {s with arithmetic, arithmeticHere := true}
  if LocalNames.starts slice then
    return {s with calls.methods := ← LocalNames.select (ctx.line r) s.calls.methods}
  if isPlaceDeclaration slice then
    let (defaults,_) ← Pass.finish (Frame.Logical.placeDefaults s.defaults)
      {path := ctx.path,tokens := ← ctx.tokens r,typeName? := (ctx.toHeaderBindings.roleTypes s.calls.knowsType)}
    return {s with defaults}
  return s.annotateSlots (annotatedBinding slice)

def mapHead (row : Substring) := RowHead.begins (RowHead.bare row) ["map"]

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

def Context.numeric (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Array Declaration) := do
  let d ← NumericTables.header r (ctx.line r)
  let tables := if d.isPrivate then s.privateTables else s.tables
  let group? := match d.words with
    | ["table",name] => if ctx.catalogNames.codes.contains name then (ctx.books ctx.path).group? name else none
    | _ => none
  let tables ← NumericTables.declare tables d group?
  let next := if d.isPrivate then {s with privateTables := tables} else {s with tables}
  return (next,#[d])

/-- A physical provider puts its target before the entry and exit clauses.
    A typed provider binds its target after the signature. -/
@[inline] def Head.provider (h : Head) :=
  (RowHead.after? h.bare "extern").isSome &&
    ((lineTokens h.source).dropWhile (fun w => w != "fn" && w != "proc") matches "proc" :: _ :: "=" :: _)

@[inline] def Head.slots (h : Head) :=
  h.proc || (RowHead.after? h.bare "method").isSome ||
    RowHead.begins h.source Bodies.ambientWords || RowHead.begins h.source ["asm","proc"] || h.provider

/-- A layout operand starts after the opcode. Slots begin after a colon. -/
def annotatedOperands (row : Substring) :=
  let head := row.trimLeft
  if let some vars := RowHead.after? head "locals" then Frame.TypeNames.hasSlotNotation vars
  else
    let args := RowHead.dropPrefix? head "type." <|> do
      let tail := head.dropWhile fun c => !c.isWhitespace && c != ':'
      guard (tail.front == ':')
      RowHead.dropPrefix? (tail.drop 1).trimLeft "type."
    args.any (Frame.TypeNames.hasSlotNotation · false)

def Context.physical (ctx : Context) (s : Scope) (r : Row) (words : List String) (body : Bool) : Except String Scope := do
  let line : Line := ⟨r.number,visibleHeader words,ctx.file,1⟩
  if RowHead.begins r.slice Bodies.ambientWords then
    let "private" :: "ambient" :: "fn" :: name :: "=" :: spelling :: expr := line.words |
      line.problem "expected ambient fn NAME = OPERATION"
    let op ← (Ambient.operation spelling expr).mapError fun msg => s!"{ctx.path}:{r.number}: {msg}"
    let frame ← Ambient.signature op
    let frame := {frame with logical := some {success := frame.ok.fields}}
    let (n,c) ← Frame.Callable.ofProcedure line ⟨name,frame,false⟩
    return {s with calls := s.calls.declare n c ctx.exportedOnly}
  Rows.Physical.readContract ctx.sites ctx.path r words
  let (header,proc) ← physicalProcedure ctx.typeName? r line words
  let s := s.annotateSlots (Frame.TypeNames.hasSlotNotation r.slice)
  let types := {ctx.types with annotatedSlots := s.calls.nominals.annotatedSlots}
  let d := types.declaration {header,procedure := some proc}
  let (n,c) ← Frame.Callable.ofProcedure header d.procedure.get!
  let c := {c with frame := c.frame.bindFrames ctx.types.bindings}
  let c := if ctx.typeName?.isNone then c else {c with binders := rawBinders r c.typeParams}
  let procedures := if ctx.sites.isEmpty || ctx.exportedOnly then s.procedures
    else s.procedures.insert r.number (header,proc)
  return {s with calls := s.calls.declare n c ctx.exportedOnly, physicalBody := body,procedures}

/-- In a grouped entry the raw `ok` clause follows `)`.
    Parenthesized exit masks still belong to the logical procedure. -/
def rawExit (ts : Array Token) := find (ts.size-2)
where
  find : Nat → Bool
    | 0 => false
    | i+1 => (ts[i+1]?.any (·.text == "ok") && ts[i]?.any (·.text == ")") &&
        ts[i+2]?.any (·.text != "(")) || find i

/-- Read Core words only when a physical frame is possible. -/
def physicalSlots? (r : Row) (roles : Bool) (ts : Array Token) : Option (Row × List String) :=
  if roles && !rawExit ts then none else
  let view := r.withTokens ts
  let words := lineTokens view.slice
  if roles && structuredSlots words then none else some (view,words)

/-- A continued entry group cannot select a raw body until the exit clauses
    arrive. Role headers still start their logical reader at the first row. -/
def Context.slots (ctx : Context) (s : Scope) (r : Row) (proc : Bool) : Except String (Scope × Entry) := do
  let first := lineTokens r.slice
  let roles := proc && structuredSlots first
  if Rows.nesting r.slice 0 == 0 then
    if roles then ctx.logical s r
    else return (← ctx.physical s r first proc,.skip)
  else
    let ts ← ctx.spelling r
    match physicalSlots? r roles ts with
    | none => ctx.worker s r fun _ => ctx.tokenHeader s r (ctx.prepareTokens ts)
    | some (view,words) => return (← ctx.physical s view words proc,.continued (ts.back!.line-r.number))

@[inline] def Entry.collected (stop : Cursor) (rows : Scope × Array Declaration) : Scope × Entry :=
  (rows.1, .group stop rows.2)

def Context.group (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Entry) :=
  let slice := r.slice
  let stop := Rows.bodyEnd slice.str r.after (Rows.nesting slice 0)
  (ctx.indented s (slice.str.extract slice.startPos ⟨stop.byte⟩) r.number).map (Entry.collected stop)

@[inline] def Context.declaration (ctx : Context) (s : Scope) (r : Row) (head : Head) : Except String (Scope × Entry) :=
  let slice := r.slice
  let bare := head.bare
  if RowHead.begins bare ["map"] then (ctx.mapping s r).map (Entry.collected r.after)
  else if (RowHead.after? bare "table").isSome then
    (ctx.numeric s r).map fun rows => Entry.collected (Rows.endIndented slice.str r.after) rows
  else if (RowHead.after? bare "codes").isSome then
    let (stop,d) := codeDeclaration slice.str r.after ⟨r.number,catalogWords slice,ctx.file,1⟩
    let d := {d with exported := RowHead.begins slice ["pub"], body := Frame.CodeColumns.annotate d.body}
    (ctx.catalog s r stop d).map (Entry.collected stop)
  else if indentedHead slice then ctx.group s r
  else if Bodies.isSignatureDeclaration slice then do
    let (next,n) ← ctx.signature s r
    return (next,.group (r.through n).after #[])
  else if head.foreign then ctx.logical s r
  else do return (← ctx.ordinary s r,.skip)

def Scope.implement (s : Scope) (r : Row) (rest : Substring) : Scope :=
  {s with physicalBody := (implementationFrame? rest).isSome
          implementations := s.implementations.push ⟨r,s.qualifier,⟨s.signatures,s.defaults⟩⟩}

def Context.plan (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Entry) :=
  let slice := r.slice
  if s.physicalBody then
    let next := s.annotateSlots (annotatedOperands slice)
    .ok ({next with physicalBody := procedureRow true slice},.skip)
  else if !Rows.topLevel slice then .ok (s,.skip)
  else if let some rest := RowHead.after? slice "implements" then .ok (s.implement r rest,.skip)
  else
    let head := Head.read slice
    -- Plain layouts supply grants without replacing any physical rows.
    if let some ws := layoutHeader? head.bare then
      if scopedFields ws then ctx.group s r else do
        let d := {header := ⟨r.number,.text ws,ctx.file,1⟩,exported := slice.startPos != head.bare.startPos}
        let (_,d) := codeBody slice.str r.after d
        return (ctx.frameScope s (← Frontend.Layouts.schema (ctx.file.getD "") s.frames d) d,.skip)
    else if head.fn then ctx.logical s r
    else if head.slots then ctx.slots s r head.proc
    else ctx.declaration s r head

def Context.step (ctx : Context) (r : Row) (s : State) : Except String (State × Rows.Extent) := do
  let ⟨scope,headers,inferred,interfaces⟩ := s
  let (scope,entry) ← ctx.plan scope r
  return ({scope,headers,inferred,interfaces} : State).register r entry

end Vive.Source.Headers
