-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.PrivateTypes
import Vive.Source.Ambient
import Vive.Source.Bodies
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.VariantCodes

/-! Bind a module's declarations in source order before elaborating
    bodies. The lexical scope changes at each header. The body pass
    uses two caches keyed by the original header line number. -/
namespace Vive.Source

/-- Public declarations in this file and the scope for names imported here.
    Keep them separate so local declarations take effect in source order. -/
structure InputTemplates where
  own : Surface.Frame.DeclarationFamilies := {}
  imports : Surface.Frame.TemplateScope := {}

def InputTemplates.lookup (s : InputTemplates) : Surface.Frame.InputLookup := fun name =>
  if name.startsWith ".." then ((s.own[name]?).bind (·.inputs?)).map Except.ok else
  let key := Surface.Frame.Logical.publicKey name
  match s.imports.lookup? key with
  | some row => some <| row.inputs?.elim (.error s!"unresolved signature '{name}' from '{row.file}'") .ok
  | none =>
    match s.imports.published.providers key with
    | a :: b :: _ => some (.error s!"ambiguous signature '{name}' from '{a.file}' and '{b.file}'")
    | _ => none

def InputTemplates.reader (s : InputTemplates) : Surface.Frame.InputScope := {inherited? := some s.lookup}

/-- Lexical names available before a file's first header. -/
structure HeaderBindings where
  types : Surface.Frame.TypeNames := {}
  inputs? : Option InputTemplates := none
  deriving Inhabited

instance : Coe Surface.Frame.TypeNames HeaderBindings := ⟨fun types => {types}⟩

end Vive.Source

namespace Vive.Source.Headers
open Bodies (logicalHead isPlaceDeclaration isNamespace namespacePrefix)
open Surface hiding Cursor
open Rows (Cursor Row)

abbrev Overlays := Std.HashMap Nat Frame.PlaceTypes

def privateDefaults (defaults : Frame.PlaceTypes) (overlays : Overlays) (line : Nat) : Frame.PlaceTypes :=
  match overlays[line]? with
  | none => defaults
  | some inferred => {defaults with named := inferred.named.fold (fun m n ty => m.insert n ty) defaults.named}

structure Context extends HeaderBindings where
  file : Option String
  exportedOnly : Bool
  owned : LocalNames.OwnedTypes := {}
  locate : Line → Line
  hidden : Std.HashSet Nat
  imported : Frame.Codes := {}

def Context.path (ctx : Context) := ctx.file.getD "<source>"

def Context.line (ctx : Context) (r : Row) : Line := ⟨r.number,lineTokens r.slice,ctx.file,1⟩

structure Scope where
  physicalBody : Bool := false
  privateTypes : Overlays := {}
  privateTables : Frame.Tables := {}
  privateCases : Frame.Codes := {}
  codes : Frame.Codes := {}
  shapes : Frame.RecordShapes := {}
  tables : Frame.Tables := {}
  calls : Frame.Callables := {}
  signatures : Frame.Logical.Signatures := {}
  codeNames : List Frame.CodeSelection := []
  columnTypes : Frame.ColumnTypes := {}
  defaults : Frame.PlaceTypes := {}
  qualifier : String := ""
  receiver? : Option String := none

inductive Entry where
  | skip
  | logical (h : Frame.Logical.Header)
  | group (stop : Cursor) (ds : Array Declaration)

structure State where
  scope : Scope := {}
  headers : Bodies.Headers := {}
  interfaces : Bodies.Interfaces := {}

def Context.initial (ctx : Context) : State := {scope := {defaults := {groups := (ctx.inputs?.map (·.reader)).getD {}}}}

def State.register (s : State) (r : Row) : Entry → State × Rows.Extent
  | .skip => (s,{})
  | .logical h => ({s with headers := s.headers.insert r.number h},{})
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

def Context.codes (ctx : Context) (s : Scope) (d : Declaration) : Except String (Scope × Array Declaration) := do
  let d ← Frame.CodeColumns.qualify d ctx.locate
  let (codes,group) ← Frame.CodeColumns.declare s.codes d ctx.owned.names
  let mut tables := s.tables
  for (n,kind) in ← Frame.CodeColumns.tables d ctx.locate do tables := tables.insert n kind
  return ({s with codes,tables},#[← Frame.CodeColumns.header group d ctx.locate])

/-- Read both forms of a struct here so its implied permissions follow
    the complete field list. An ordinary product opens a block only
    when its header has no fields or permissions. -/
def productHead (row : Substring) : Bool := Id.run do
  let r := (RowHead.after? row "private").getD row
  let r := (RowHead.after? r "mobile").getD r
  if RowHead.begins r ["struct"] || RowHead.begins r ["packed"] then return true
  if RowHead.begins r ["type"] then return (lineTokens r).any Frame.TypeNames.hasNotation
  if RowHead.begins r ["variant"] || RowHead.begins r ["sealed","variant"] then
    let words := lineTokens r
    return words.any Frame.TypeNames.hasNotation || (words.dropWhile (· != "derive")).contains "zero"
  unless RowHead.begins r ["record"] || RowHead.begins r ["resource"] do return false
  let _ :: _ :: tail := lineTokens r | return false
  if tail.any (fun w => w.contains '=' || Frame.TypeNames.hasNotation w) then return true
  let members := recordMembers tail
  if members.derives.any Frame.Nominal.emptyMarker then return true
  unless members.fields.isEmpty && members.derives.isEmpty do return false
  let next := Rows.seekBy row.str (fun r pending =>
    if pending > 0 then some (pending-1)
    else if r.slice.trim.isEmpty || r.slice.trimLeft.front == '#' then some 0
    else Surface.Lexer.noteRows? r.slice) (Row.after ⟨0,row⟩) 0
  return next.2.any fun r =>
    r.slice.front.isWhitespace && !(lineTokens r.slice).head?.any declarationWord

def indentedHead (row : Substring) :=
  staticTable row || Frame.Interface.starts row || productHead row

/-- Spread a table's first column or a code family's labels in source order.
    Publish typed fields so a label such as `read` cannot become a marker. -/
private def structFields (line : Line) (codes : Frame.Codes) (words : List String) : Except String (List String) := do
  unless words.any (·.startsWith "..") do return words
  let mut out := #[]
  let mut flags := #[]
  let mut first := true
  for word in words do
    if word.startsWith ".." then
      let name := (word.drop 2).takeWhile (· != ':')
      let suffix := word.drop (2 + name.length)
      unless Identifier.valid name && suffix.length > 1 do line.problem "expected ..Collection:Type"
      let arity := match codes.namedRows? name with | some (.table t) => t.width | _ => 1
      let rows ← (({codes} : Frame.Family.Scope).rows name false arity).mapError (line.location ++ ": " ++ ·)
      if rows.isEmpty then line.problem s!"expected fields from '{name}'"
      for i in [:rows.size] do
        let key := rows[i]![0]?.getD ""
        unless Identifier.valid key true do line.problem s!"expected a field name in '{name}', found '{key}'"
        if i > 0 then out := out ++ flags
        out := out.push (key ++ suffix)
    else out := out.push word
    if word.contains ':' then
      flags := #[]
      first := true
    else if first && RecordMembers.isMarker word then flags := flags.push word
    else first := false
  return out.toList

/-- Complete groups on each line so a stray name or marker cannot
    change the next row. Nominal admission still resolves every type. -/
def indentedProduct (file : Option String) (text : String) (first : Nat) (defaultType : Option String)
    (codes : Frame.Codes := {}) : Except String Declaration := do
  let start := ({number := first - 1} : Cursor).row text
  let header : Line := ⟨first,lineTokens start.slice,file,1⟩
  let (_,_,head) := recordModifiers header.words
  let complete (line : Line) (words : List String) := do
    if head.head? == some "struct" then
      let ws ← structFields line codes (Frame.Nominal.initializedFields words defaultType)
      return defaultType.elim ws (fun ty => RecordMembers.defaultGroup ty true ws)
    if head.head? == some "record" then return Frame.Nominal.initializedFields words
    return words
  let (fields,traits) ← Rows.foldM text (fun r (state : Array String × List String) => do
    if let some n := Surface.Lexer.noteRows? r.slice then
      return (state,r.after.extent (Bodies.afterNote r n))
    let words := lineTokens r.slice
    let word :: _ := words | return (state,{})
    let line : Line := ⟨r.number,words,file,1⟩
    unless state.2.isEmpty do line.problem "derive must end the product"
    if word == "derive" then return ((state.1,words),{})
    if declarationWord word then
      line.problem "expected fields, indent only members of the product"
    let words ← complete line words
    unless words.getLast!.contains ':' && (RecordMembers.expand [] [] (RecordMembers.selections words).1).isSome do
      line.problem "expected a complete typed field group on this line"
    return ((state.1 ++ words.toArray,[]),{})) start.after (#[],[])
  if let "packed" :: name :: rest := head then
    unless traits.isEmpty do header.problem "a packed layout describes borrowed bytes"
    return {header := {header with content := .text (Frame.Nominal.packedWords name (rest ++ fields.toList))}}
  if let "struct" :: name :: rest := head then
    if !traits.isEmpty || rest.contains "derive" then header.problem "struct already derives copy and forget"
    let inlineFields := (recordMembers rest).fields
    if !fields.isEmpty && !inlineFields.isEmpty then
      header.problem "put struct fields on the header or in an indented block"
    let layout := rest.take (rest.length - inlineFields.length)
    let modifier := header.words.take (header.words.length - head.length)
    let inlineFields ← complete header inlineFields
    let product := Frame.Nominal.structWords modifier name (layout ++ inlineFields ++ fields.toList)
    return ← Frame.Nominal.declaration header product
  let (declaration,inlineTraits) := header.words.span (· != "derive")
  Frame.Nominal.declaration header ((← complete header declaration) ++ fields.toList ++ inlineTraits ++ traits)

def Context.variant (ctx : Context) (s : Scope) (decl : Declaration) : Scope := Id.run do
  let d := ctx.types.declaration decl
  let s := {s with calls := s.calls.withType d}
  if decl.words.head? == some "private" then
    if ctx.exportedOnly then return s
    return {s with privateCases := s.privateCases.includeVariant d.header}
  return {s with codes := s.codes.includeVariant d.header, shapes := s.shapes.add d.words}

def Context.indented (ctx : Context) (s : Scope) (text : String) (first : Nat) :
    Except String (Scope × Array Declaration) := do
  let row := (({} : Cursor).row text).slice
  if staticTable row then
    let d ← Frame.LiteralTable.read ctx.file text first
    let name := d.header.words[2]!
    if s.codes.staticTables.contains name then
      failAt ctx.path (Site.atPosition first 1) "S_SYNTAX" s!"duplicate static table '{name}'"
    return ({s with codes := s.codes.includeTable d},#[d])
  let ds ← if Frame.Interface.starts row then
      Frame.Interface.indented ctx.file text first ⟨s.signatures, s.defaults⟩
    else
      let codes := {s.codes with
        inheritedRows? := ctx.imported.namedRows?
        indirect := some fun n => s.privateCases.group? n <|> ctx.imported.group? n}
      pure #[← indentedProduct ctx.file text first s.defaults.defaultType (Frame.Logical.CodeScope.withTypes codes ctx.types)]
  if Frame.variantHead row then return (ctx.variant s ds[0]!, ds.map ctx.types.declaration)
  let ds := ds.map ctx.types.declaration
  let mut calls := s.calls
  let mut shapes := s.shapes
  for d in ds do
    calls := (calls.withType d).withImplementation d
    if let some p := d.procedure then
      let (name,c) ← Frame.Callable.ofProcedure d.header p
      calls := calls.declare name c ctx.exportedOnly
    shapes ← importShape shapes d
  return ({s with calls,shapes},ds)

/-- Each pair brackets one symbolic count, excluding the closing bracket. -/
def dimensionUses (ts : Array Token) (suffixEnd := ts.size) : Array (Nat × Nat) := Id.run do
  let mut arrays := []
  let mut uses := #[]
  for i in [:ts.size] do
    match ts[i]!.text with
    | "<" => arrays := (ts[i-1]!.text == "array") :: arrays
    | ">" => arrays := arrays.drop 1
    | ">>" => arrays := arrays.drop 2
    | "," | "[" =>
      let suffix := ts[i]!.text == "["
      if (if suffix then i >= suffixEnd else arrays.head? != some true) then continue
      if let some stop := Frame.Dimension.stop? ts (i+1) suffix then
        uses := uses.push (i+1,stop)
    | _ => pure ()
  return uses

/-- Indexed headers keep their physical source interval even when
    a catalog supplies its first row of fields on the header. -/
structure HeaderRow extends Row where
  within : slice.startPos.byteIdx ≤ slice.str.utf8ByteSize
  ends : slice.stopPos.byteIdx = lineEnd slice.str slice.startPos.byteIdx
  owned : LocalNames.OwnedTypes := {}

def HeaderRow.qualify (r : HeaderRow) := r.owned.name r.number

instance : Inhabited HeaderRow := ⟨⟨Cursor.row {} "",Nat.le_refl _,rfl,{}⟩⟩

structure Dimensions where
  owned : LocalNames.OwnedTypes := {}
  counts : Array (Array Token) := #[]
  localCases : Array HeaderRow := #[]
  groups : Array HeaderRow := #[]

private def scan (src : String) (requests : Bool)
    (expanded : Option (Unit → Option Dimensions) := none) : Dimensions := Id.run do
  let mut replacement := expanded
  let mut info : Dimensions := {}
  let mut cursor : Cursor := {}
  let mut section_ := Rows.Section.declarations
  let hidden := Thunk.mk fun _ => Comments.hidden src
  while live : cursor.byte < src.utf8ByteSize do
    let r : HeaderRow := ⟨cursor.row src,Nat.le_of_lt live,rfl,{}⟩
    cursor := r.toRow.after
    let (next,header) := section_.advance r.slice
    let owner := header && (LocalNames.typeNamespace? r.slice).isSome
    let group := header &&
      (RowHead.begins r.slice ["codes"] || staticTable r.slice || staticCodes r.slice || Frame.ColumnTypes.starts r.slice)
    let variant := header && Frame.variantHead r.slice
    -- Compute the file-wide comment mask only if this row can change the index or section.
    if (next != section_ || owner || group || variant) && !hidden.get.contains r.number then
      section_ := next
      if owner then info := {info with owned := LocalNames.owned src hidden.get}
      if group then info := {info with groups := info.groups.push r}
      if variant then
        if RowHead.begins r.slice ["private"] then info := {info with localCases := info.localCases.push r}
        else info := {info with groups := info.groups.push r}
    if !requests then continue
    if let some read := replacement then
      if Frame.FamilyDirective.applies r.slice ||
          Frame.FamilyDirective.selection r.slice || Frame.FamilyDirective.invokes r.slice then
        if let some dims := read () then return dims
        replacement := none
    let text := r.slice.dropWhile fun c => c != '<' && c != '['
    if text.isEmpty then continue
    -- Skip rows without the delimiters in order before asking the lexer.
    let slot := (text.dropWhile (· != '<')).dropWhile (· != ',')
    let mark := fun (s : Substring) => s.dropWhile (fun c => !":.+-*/%(".contains c)
    unless (mark slot).contains '>' || (mark (text.dropWhile (· != '['))).contains ']' do continue
    let .ok ts := lexFrame "" r.slice.toString r.number | continue
    for (i,stop) in dimensionUses ts do
      info := {info with counts := info.counts.push (ts.extract i stop)}
  if info.owned.start == 0 then return info
  let attach := fun (r : HeaderRow) => {r with owned := info.owned}
  return {info with groups := info.groups.map attach, localCases := info.localCases.map attach}

/-- Once a directive selects the expanded source, its rows replace the entire input. -/
def dimensions (src : String) (expanded : Unit → Option String) :=
  scan src true (some fun _ => (expanded ()).map (fun text => scan text true))

def groups (src : String) := (scan src false).groups

def dimensionTokens (env : Frame.TypeNames) (ts : Array Token) : Array Token := Id.run do
  let mut out := #[]
  let mut start := 0
  -- An index in an inline expression uses its lexical values.
  let headerEnd := (Frame.Logical.bodyMarker? ts (results := true)).getD ts.size
  for (i,stop) in dimensionUses ts headerEnd do
    let some value := env.bindings[Frame.Dimension.key (ts.extract i stop)]? | continue
    out := (out ++ ts.extract start i).push {ts[i]! with text := value}
    start := stop
  return if start == 0 then ts else out ++ ts.extract start ts.size

def Context.tokens (ctx : Context) (r : Row) : Except String (Array Token) := do
  let ts ← lexFrame ctx.path r.slice.toString r.number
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
  return {h with declaration := {d with header}}

def assemblyPrefix (ts : Array Token) :=
  ts[0]?.any (·.text == "private") && ts[1]?.any (·.text == "asm")

def Context.header (ctx : Context) (s : Scope) (r : Row) (overlays : Overlays) := do
  let tokens ← ctx.tokens r
  let assembly := assemblyPrefix tokens
  let input := if assembly then tokens.eraseIdx! 1 else tokens
  let h ← Frame.Logical.parseTokens ctx.path ctx.file input s.signatures
    (privateDefaults s.defaults overlays r.number) s.qualifier
  if assembly then assemblyHeader input h else pure h

def Context.resolve (ctx : Context) (s : Scope) (r : Row) : Except String (Overlays × Frame.Logical.Header) := do
  match ctx.header s r s.privateTypes with
  | .ok h => return (s.privateTypes,h)
  | .error e =>
    unless s.privateTypes.isEmpty && Bodies.privateHead r.slice do throw e
    -- The first incomplete private header requests evidence from typed callers.
    let privateTypes ← PrivateTypes.infer ctx.path r.slice.str s.defaults.groups
    return (privateTypes,← ctx.header s r privateTypes)

def Context.hiddenName? (ctx : Context) (r : Row) : Except String (Option String) := do
  unless ctx.exportedOnly && Bodies.privateHead r.slice do return none
  let tokens := Frame.Logical.explicitHeader (← Surface.lexFrame ctx.path r.slice.toString r.number)
  if (Frame.Logical.siblingAt? tokens (Frame.Logical.argumentStart tokens)).isSome then return none
  return some tokens[2]!.text

/-- A binding covers the operations whose first input names the provider's
    receiver type. The declared procedure name keeps its namespace prefix. -/
def Scope.bindProvider (s : Scope) (d : Declaration) : Declaration := Id.run do
  let some receiver := s.receiver? | return d
  let some proc := d.procedure | return d
  let some arg := proc.frame.formals.find? (·.live) | return d
  let some ty := arg.type | return d
  let .ok heads := Frame.Callables.receiverHeads (ty.splitOn "@").head! | return d
  if !heads.contains receiver then return d
  let localName := ((proc.name.drop s.qualifier.length).splitOn "<").head!
  return {d with procedure := some {proc with frame.providerMethod? := some localName}}

def Context.logical (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Entry) := do
  if let some name ← ctx.hiddenName? r then
    return ({s with calls := s.calls.hide (s.qualifier ++ name) (ctx.line r)},.skip)
  let (privateTypes,h) ← ctx.resolve s r
  let h := {h with declaration := s.bindProvider (ctx.types.declaration h.declaration h.resolved), codeNames := s.codeNames}
  let (name,callable) ← Frame.Callable.ofProcedure h.declaration.header h.declaration.procedure.get!
  let calls := s.calls.declare name callable ctx.exportedOnly h.declaration.peer?
  let calls := if RowHead.begins r.slice ["extern"] then calls.hide name (ctx.line r) else calls
  return ({s with privateTypes,calls},if ctx.exportedOnly then .skip else .logical h)

def addTable (tables : Frame.Tables) : List String → Frame.Tables
  | ["table",n,ty] => tables.insert n (NumericTables.kind ty)
  | ["table",n,_,"offsets",offsets,_] => (tables.insert n (.rows offsets)).insert offsets .word
  | _ => tables

def Context.ordinary (ctx : Context) (s : Scope) (r : Row) : Except String Scope := do
  let slice := r.slice
  let starts := RowHead.begins slice
  if starts ["import","proc"] then
    let ["import","proc",name] := lineTokens slice | throw "expected import proc NAME"
    return {s with calls.bindings := s.calls.bindings.insert name}
  if isNamespace slice then
    let (qualifier,receiver?) ← Bodies.namespaceHeader ctx.path r.number slice
    return {s with qualifier, receiver? := receiver?.map ctx.types.resolve}
  if LocalNames.starts slice then return s
  if Frame.variantHead slice then return ctx.variant s {header := ctx.line r}
  let product := (RowHead.after? slice "private").getD slice
  let product := (RowHead.after? product "mobile").getD product
  if ["record","type","resource","host"].any (fun k => RowHead.begins product [k]) then
    let d := ctx.types.declaration {header := ctx.line r}
    let shapes ← importShape s.shapes d
    return {s with calls := s.calls.withType d,shapes}
  if starts ["table"] then return {s with tables := addTable s.tables (lineTokens slice)}
  if starts ["private","table"] && !ctx.exportedOnly then
    return {s with privateTables := addTable s.privateTables (lineTokens slice).tail!}
  if isPlaceDeclaration slice then
    let ((defaults,_),_) ← Pass.finish (Frame.Logical.placeSettings s.defaults) {path := ctx.path,tokens := ← ctx.tokens r}
    return {s with defaults}
  if Frame.ColumnTypes.starts slice then
    return {s with columnTypes := ← Frame.ColumnTypes.read (ctx.line r)}
  if Bodies.isCodeSelection slice then
    let names ← Frame.Logical.CodeScope.fileNames ctx.path (← ctx.tokens r)
    return {s with codeNames := names}
  if Bodies.isSignatureDeclaration slice then
    let headers ← Frame.Logical.scopedSignature ⟨s.signatures,s.defaults⟩ ctx.path (← ctx.tokens r) ctx.types.resolve
    return {s with signatures := headers.signatures, defaults := headers.defaults}
  if starts Bodies.ambientWords then
    let "private" :: "ambient" :: name :: spelling :: expr := lineTokens slice | return s
    let op ← (Ambient.operation spelling expr).mapError fun msg => s!"{ctx.path}:{r.number}: {msg}"
    let frame ← Signature.parse (← Ambient.signature op)
    let frame := {frame with logical := some {success := op.outputNames}}
    let (n,c) ← Frame.Callable.ofProcedure (ctx.line r) ⟨name,frame,false⟩
    return {s with calls := s.calls.declare n c ctx.exportedOnly}
  if [["proc"],["private","proc"],["policy","proc"],["foreign"],["private","foreign"],
      ["method"],["private","method"],["private","asm","proc"]].any starts then
    let header := ctx.line r
    let proc ← Declaration.parseProcedure {header}
    let d := ctx.types.declaration {header,procedure := some proc}
    let (n,c) ← Frame.Callable.ofProcedure header d.procedure.get!
    return {s with calls := s.calls.declare n c ctx.exportedOnly, physicalBody := procedureRow false slice}
  return s

def numericTableHead (row : Substring) : Bool :=
  if RowHead.begins row ["table"] then NumericTables.starts (lineTokens row)
  else RowHead.begins row ["private","table"] && NumericTables.starts (lineTokens row).tail!

def Context.numeric (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Array Declaration) := do
  let d ← NumericTables.header r (ctx.line r)
  let d := {d with body := s.columnTypes.annotate d.body}
  let tables ← NumericTables.declare (if d.isPrivate then s.privateTables else s.tables) d
  let next := if d.isPrivate then {s with privateTables := tables} else {s with tables}
  return (next,#[d])

def Context.plan (ctx : Context) (s : Scope) (r : Row) : Except String (Scope × Entry) := do
  let slice := r.slice
  if s.physicalBody then return ({s with physicalBody := procedureRow true slice},.skip)
  if slice.front.isWhitespace || slice.front == '#' || ctx.hidden.contains r.number then return (s,.skip)
  if numericTableHead slice then
    let (next,ds) ← ctx.numeric s r
    return (next,.group (NumericTables.stop slice.str r.after) ds)
  if RowHead.begins slice ["codes"] then
    let (stop,d) ← codeDeclaration slice.str r.after (ctx.line r)
    let (next,ds) ← ctx.codes s {d with header := LocalNames.nameCodes (ctx.owned.name r.number) d.header, body := s.columnTypes.annotate d.body}
    return (next,.group stop ds)
  if indentedHead slice then
    let stop := Rows.endIndented slice.str r.after
    let (next,ds) ← ctx.indented s (slice.str.extract slice.startPos ⟨stop.byte⟩) r.number
    return (next,.group stop ds)
  if logicalHead slice then ctx.logical s r
  else return (← ctx.ordinary s r,.skip)

def Context.step (ctx : Context) (r : Row) (s : State) : Except String (State × Rows.Extent) := do
  let ⟨scope,headers,interfaces⟩ := s
  let (scope,entry) ← ctx.plan scope r
  return ({scope,headers,interfaces} : State).register r entry

end Vive.Source.Headers
