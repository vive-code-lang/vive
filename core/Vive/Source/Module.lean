-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.ValueContracts
import Vive.Surface.Framed
import Vive.Surface.Frame.Module
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Family
import Vive.Source.FileNames
import Vive.Source.Reachable
import Vive.Source.PrivateTypes
import Vive.Source.Ambient
import Vive.Source.Procedure

namespace Vive.Source

private def logicalHead (s : Substring) :=
  ["fn ","private fn ","policy fn ","extern ","pub extern "].any fun k => (s.dropPrefix? k.toSubstring).isSome

/-- Plain files avoid signature collection entirely. A logical procedure may
    call a later definition, so bind its frame before lowering its body. -/
private def hasHeader (source : String) (pred : Substring → Bool) := Id.run do
  let mut pos : String.Pos := 0
  while !source.atEnd pos do
    let stop : String.Pos := ⟨lineEnd source pos.byteIdx⟩
    if pred ⟨source,pos,stop⟩ then return true
    pos := ⟨stop.byteIdx+1⟩
  return false

private def isPlaceDeclaration (s : Substring) :=
  ["places ","places:"].any fun p => (s.dropPrefix? p.toSubstring).isSome

private def isNamespace (s : Substring) :=
  s.trimRight == "namespace".toSubstring || (s.dropPrefix? "namespace ".toSubstring).isSome

private def namespacePrefix (path : String) (line : Nat) (s : Substring) : Except String String :=
  match lineTokens s with
  | ["namespace"] => pure ""
  | ["namespace",name] =>
    if Identifier.valid name then pure (name ++ "_")
    else Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"
  | _ => Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"

private def familyHead (s : Substring) :=
  Surface.Frame.hasCodeLookup s ||
  ["static for ","family ","fragment ","instantiate "].any (fun k => (s.dropPrefix? k.toSubstring).isSome) ||
    (s.front.isWhitespace && (s.trimLeft.dropPrefix? "expand ".toSubstring).isSome)
private def needsFrameImports (s : String) (includeValues := false) : Bool := hasHeader s fun row =>
  (row.dropPrefix? "codes ".toSubstring).isSome ||
  logicalHead row || Surface.Frame.Interface.starts row || familyHead row || (row.dropPrefix? "signature ".toSubstring).isSome || ((row.trimLeft.dropPrefix? "surface ".toSubstring).isSome &&
    (includeValues || lineTokens row == ["surface","frame","{"]))

def expandFrame (file : Option String) (source : String) (families : Surface.Frame.DeclarationFamilies := {}) : Except String (Option Surface.Frame.Expansion) :=
  if hasHeader source familyHead then Surface.Frame.expandFamilies (file.getD "<source>") source families else pure none

/-- The lexical interface needed to elaborate a logical procedure. Types and
    call modes come from the same captured sources, including package replay. -/
structure FrameInterface where
  calls : Surface.Frame.Callables := {}
  shapes : Surface.Frame.RecordShapes := {}
  tables : Surface.Frame.Tables := {}
  codes : Surface.Frame.Codes := {}
  families : Surface.Frame.DeclarationFamilies := {}
  deriving Inhabited

def FrameInterface.importFields (env provider : FrameInterface) : FrameInterface :=
  {calls := env.calls,
   codes := env.codes.includeDirect provider.codes,
   shapes := provider.shapes.fold (fun m n s => m.insert n s) env.shapes,
   tables := provider.tables.fold (fun m n rows => m.insert n rows) env.tables,
   families := provider.families.fold (fun m n f => m.insert n f) env.families}

def FrameInterface.includeProvider (env provider : FrameInterface) : FrameInterface :=
  {env.importFields provider with calls := env.calls.withLocals provider.calls}

abbrev CodeOrigins := Std.HashMap String (String × Surface.Frame.CodeGroup)

def CodeOrigins.addProvider (origins : CodeOrigins) (file : String) (provider : FrameInterface) : CodeOrigins :=
  provider.codes.direct.fold (fun index name group => index.insert name (file,group)) origins

/-- Gather the direct imports of one file. Resolve a code family from a
    transitive provider on demand, sharing the call resolver's lazy path set. -/
def FrameInterface.importProviders (calls : Surface.Frame.Callables) (deps : List String)
    (headers : Std.HashMap String FrameInterface) (origins : CodeOrigins) (paths : Thunk Reachable.Paths) :
    FrameInterface :=
  let env := deps.foldl (fun scope dep => scope.importFields (headers.getD dep {})) {calls}
  if !origins.isEmpty && !deps.isEmpty then
    let indirect := fun name => do
      let (origin,values) ← origins[name]?
      guard (paths.get.contains origin)
      return values
    {env with codes := {env.codes with indirect := some indirect}}
  else env

/-- Already parsed module headers supply the same lexical information as the
    line-oriented declaration pass, including forward references. -/
def FrameInterface.ofModule (m : Module) (exportedOnly := false) : Except String FrameInterface := do
  let mut calls := {}
  let mut shapes := {}
  let mut tables := {}
  let mut codes : Surface.Frame.Codes := {}
  for d in m.declarations do
    codes ← codes.add (Surface.Frame.CodeColumns.vocabulary d)
    calls := (calls.withAlias d).withImplementation d
    if let some p ← d.procedure? then
      let (name,c) ← Surface.Frame.Callable.ofProcedure d.header p
      calls := calls.declare name c exportedOnly
    if exportedOnly && (d.isPrivate || d.words.head? == some "resource") then
      if let "record" :: raw :: fields := d.words then
        if (recordMembers fields).anchor.isSome then
          let (name,parameters) ← Core.declaredName raw
          shapes := shapes.insert name {parameters,fields := [],anchored := true}
      continue
    shapes := Surface.Frame.RecordShapes.add shapes d.words
    for (name,kind) in ← Surface.Frame.CodeColumns.tables d do tables := tables.insert name kind
    if let ["table",n,_] := d.words then
      unless tables.contains n do tables := tables.insert n .word
  return {calls,shapes,tables,codes}

private def readFrameModule (path source : String) (file : Option String) :
    Except String (String × Surface.Frame.Pending) := do
  let (name,places,_) ← frameWithValues path source file
  return (name,places)

private def lowerFrame (p : Surface.Frame.Pending) (path : String) (imports : FrameInterface := {}) :
    Except String Module := do
  let env := imports.includeProvider (← FrameInterface.ofModule p.unit)
  let mut declarations := #[]
  for d in p.unit.declarations do
    let group ← match p.bodies[(d.header.number,d.header.column)]? with
      | none => Surface.Frame.Interface.elaborate env.calls d
      | some body =>
        Surface.Frame.lower path p.unit.file d body.tokens body.logical
          (shapes := env.shapes) (calls := env.calls) (tables := env.tables)
    declarations := declarations ++ group
  return {p.unit with declarations}

private def privateDefaults (defaults : Surface.Frame.PlaceTypes)
    (overlays : Std.HashMap Nat Surface.Frame.PlaceTypes) (line : Nat) : Surface.Frame.PlaceTypes :=
  match overlays[line]? with
  | none => defaults
  | some inferred => {defaults with named := inferred.named.fold (fun m n ty => m.insert n ty) defaults.named}

/-- The logical declarations and their bodies share an expansion and line
    numbering. Keep their parsed headers until the bodies have been lowered. -/
structure FrameSource where
  expansion : Option Surface.Frame.Expansion := none
  headers : Std.HashMap Nat Surface.Frame.Logical.Header := {}
  interfaces : Std.HashMap Nat (Nat × String.Pos × Array Declaration) := {}
  scope : FrameInterface := {}
  privateTables : Surface.Frame.Tables := {}
  deriving Inhabited

def frameHeaders (source : String) (file : Option String) (exportedOnly := false)
    (types : Surface.Frame.TypeNames := {}) (locate : Line → Line := id) : Except String FrameSource := do
  let mut privateTypes : Std.HashMap Nat Surface.Frame.PlaceTypes := {}
  let mut headers := {}
  let mut interfaces := {}
  let mut privateTables := {}
  let mut codes : Surface.Frame.Codes := {}
  let mut shapes := {}
  let mut tables := {}
  let mut calls : Surface.Frame.Callables := {}
  let mut signatures : Surface.Frame.Logical.Signatures := {}
  let mut defaults : Surface.Frame.PlaceTypes := {}
  let mut qualifier := ""
  let mut pos : String.Pos := 0
  let mut line := 0
  while !source.atEnd pos do
    let stop : String.Pos := ⟨lineEnd source pos.byteIdx⟩
    let slice : Substring := ⟨source,pos,stop⟩
    pos := ⟨stop.byteIdx+1⟩
    line := line+1
    if slice.front.isWhitespace || slice.front == '#' then continue
    if (slice.dropPrefix? "import proc ".toSubstring).isSome then
      let ["import","proc",name] := lineTokens slice | throw "expected import proc NAME"
      calls := {calls with bindings := calls.bindings.insert name}
      continue
    if (slice.dropPrefix? "codes ".toSubstring).isSome then
      let first := line
      let header : Line := ⟨line,lineTokens slice,file,1⟩
      let mut body := #[]
      repeat
        if source.atEnd pos then header.problem "expected end after code names"
        let stop : String.Pos := ⟨lineEnd source pos.byteIdx⟩
        let row : Substring := ⟨source,pos,stop⟩
        pos := ⟨stop.byteIdx+1⟩
        line := line+1
        let words := lineTokens row
        if !row.front.isWhitespace && words == ["end"] then break
        if !words.isEmpty then body := body.push (⟨line,.text words,file,1⟩ : Line)
      let d : Declaration := {header,body}
      let (scope,group) ← codes.declare (Surface.Frame.CodeColumns.vocabulary d)
      codes := scope
      for (n,kind) in ← Surface.Frame.CodeColumns.tables d locate do tables := tables.insert n kind
      interfaces := interfaces.insert first (line,pos,#[← Surface.Frame.CodeColumns.header group d locate])
      continue
    if Surface.Frame.Interface.starts slice then
      let first := line
      while !source.atEnd pos do
        let stop : String.Pos := ⟨lineEnd source pos.byteIdx⟩
        let row : Substring := ⟨source,pos,stop⟩
        if !row.trim.isEmpty && !row.front.isWhitespace && row.front != '#' then break
        pos := ⟨stop.byteIdx+1⟩
        line := line+1
      let ds ← Surface.Frame.Interface.indented file (source.extract slice.startPos pos) first
      let ds := ds.map types.declaration
      interfaces := interfaces.insert first (line,pos,ds)
      for d in ds do
        calls := calls.withImplementation d
        if let some p := d.procedure then
          let (name,c) ← Surface.Frame.Callable.ofProcedure d.header p
          calls := calls.declare name c exportedOnly
        if !d.isPrivate then shapes := shapes.add d.words
      continue
    if isNamespace slice then
      qualifier ← namespacePrefix (file.getD "<source>") line slice
      continue
    -- Private logical parameters may depend on a typed implementation body.
    -- Importers only need the name and location for visibility diagnostics.
    if exportedOnly && (slice.dropPrefix? "private fn ".toSubstring).isSome then
      let tokens ← Surface.lexFrame (file.getD "<source>") slice.toString line
      calls := calls.hide (qualifier ++ tokens[2]!.text) ⟨line,lineTokens slice,file,1⟩
      continue
    if exportedOnly && (slice.dropPrefix? "private table ".toSubstring).isSome then continue
    if ["record ","mobile record ","variant ","mobile variant ","type ","host "].any
        (fun k => (slice.dropPrefix? k.toSubstring).isSome) then
      let d := types.declaration {header := ⟨line,lineTokens slice,file,1⟩}
      calls := calls.withAlias d
      shapes := Surface.Frame.RecordShapes.add shapes d.words
    else if ["table ","private table "].any (fun k => (slice.dropPrefix? k.toSubstring).isSome) then
      let raw := lineTokens slice
      let add := fun (tables : Surface.Frame.Tables) (words : List String) =>
        match words with
        | ["table",n,_] => tables.insert n .word
        | ["table",n,_,"offsets",offsets,_] => (tables.insert n (.rows offsets)).insert offsets .word
        | _ => tables
      if raw.head? == some "private" then privateTables := add privateTables raw.tail!
      else tables := add tables raw
    else if isPlaceDeclaration slice then
      defaults ← Surface.Frame.Logical.placeTypes (file.getD "<source>") line slice.toString defaults
    else if (slice.dropPrefix? "signature ".toSubstring).isSome then
      let (n,sig) ← Surface.Frame.Logical.signature (file.getD "<source>") line slice.toString defaults
      if signatures.contains n then
        Surface.failAt (file.getD "<source>") (Surface.Site.atPosition line 1) "S_SIGNATURE" s!"duplicate signature '{n}'"
      signatures := signatures.insert n sig
    else if logicalHead slice then
      let path := file.getD "<source>"
      let read := fun types => Surface.Frame.Logical.header path file line slice.toString signatures
        (privateDefaults defaults types line) qualifier
      let h ← match read privateTypes with
        | .ok h => pure h
        | .error e => do
          unless privateTypes.isEmpty && (slice.dropPrefix? "private fn ".toSubstring).isSome do throw e
          -- The first incomplete private header requests caller evidence for
          -- all private type holes in this file. Complete headers parse once.
          privateTypes ← PrivateTypes.infer path source
          read privateTypes
      let h := {h with declaration := types.declaration h.declaration}
      if !exportedOnly then headers := headers.insert line h
      let (name, callable) ← Surface.Frame.Callable.ofProcedure h.declaration.header h.declaration.procedure.get!
      calls := calls.declare name callable exportedOnly
      if (slice.dropPrefix? "extern ".toSubstring).isSome then
        calls := calls.hide name ⟨line,lineTokens slice,file,1⟩
    else if (slice.dropPrefix? "private ambient ".toSubstring).isSome then
      let "private" :: "ambient" :: name :: spelling :: expr := lineTokens slice | continue
      let op ← (Ambient.operation spelling expr).mapError fun msg => s!"{file.getD "<source>"}:{line}: {msg}"
      let frame ← Signature.parse (← Ambient.signature op)
      let frame := {frame with logical := some ⟨[], [], op.outputNames, []⟩}
      let (name, callable) ← Surface.Frame.Callable.ofProcedure ⟨line,lineTokens slice,file,1⟩ ⟨name,frame,false⟩
      calls := calls.declare name callable exportedOnly
    else if ["proc ","private proc ","policy proc ","foreign ","private foreign ",
             "method ","private method ","private asm proc "].any
        (fun k => (slice.dropPrefix? k.toSubstring).isSome) then
      let header : Line := ⟨line,lineTokens slice,file,1⟩
      let proc ← Declaration.parseProcedure {header}
      let d := types.declaration {header,procedure := some proc}
      let (name, callable) ← Surface.Frame.Callable.ofProcedure header d.procedure.get!
      calls := calls.declare name callable exportedOnly
  return {headers,interfaces,scope := {calls,shapes,tables,codes},privateTables}

/-- Offset zero begins the first row. Each endpoint counts elements of the
    declared width, including every decoded byte of a u8 string. -/
private def finishBlock (result : Module) (d : Declaration) : Except String Module := do
  let ["table",name,width,"offsets",index,indexWidth] := d.words |
    return {result with declarations := result.declarations.push d}
  let mut count := 0
  let mut endpoints := #[{d.header with content := ["0"]}]
  for row in d.body do
    for item in row.words do
      if width == "u8" && item.startsWith "\"" then
        let bytes ← (Core.ByteLiterals.decode item).mapError fun msg => s!"{row.location}: {msg}"
        count := count + bytes.size
      else count := count + 1
    endpoints := endpoints.push {row with content := [toString count]}
  let header := fun n w => {d.header with content := (if d.isPrivate then ["private"] else []) ++ ["table",n,w]}
  let tables := result.declarations.push {d with header := header name width}
  return {result with declarations := tables.push {header := header index indexWidth, body := endpoints}}

/-- Map locations in expanded source back to the originating file or template. -/
def locateDeclaration (expanded : Surface.Frame.Expansion) (d : Declaration) : Declaration :=
  let locate := expanded.locate
  {d with header := locate d.header, body := d.body.map locate}

def prepareFrame (source : String) (file : Option String)
    (families : Surface.Frame.DeclarationFamilies) (exportsOnly := false)
    (types : Surface.Frame.TypeNames := {}) : Except String FrameSource := do
  let expansion ← expandFrame file source families
  let some e := expansion | return ← frameHeaders source file exportsOnly types
  let parsed ← (frameHeaders e.source file exportsOnly types).mapError (e.locateError file)
  let calls := parsed.scope.calls.mapOrigins e.locate
  return {parsed with expansion, scope := {parsed.scope with calls}}

def hasEmbedded (src : String) :=
  hasHeader src fun row => (row.trimLeft.dropPrefix? "surface ".toSubstring).isSome

structure Embedded where
  frames : Array (Declaration × Array Surface.Token × Surface.Frame.RecordShapes) := #[]
  values : Array (Nat × Option String × Nat × String) := #[]

def coreBodies (source : String) (file : Option String) (imports : FrameInterface)
    (prepared : FrameSource) (retain : Bool) : Except String (Module × Embedded) := do
  let path := file.getD "<source>"
  let interface := imports.includeProvider prepared.scope
  let tables := prepared.privateTables.fold (fun m n t => m.insert n t) interface.tables
  let mut result : Module := { file }
  let mut shapes := imports.shapes
  let mut framePlaces : Std.HashMap String (List Formal) := {}
  let mut arithmetic := WordArithmetic.checked
  let mut defaults : Surface.Frame.PlaceTypes := {}
  let mut qualifier := ""
  let mut current : Option Declaration := none
  let mut pos : String.Pos := 0
  let mut number := 0
  let mut structured := #[]
  let mut frames := #[]
  while !source.atEnd pos do
    let lineStart := pos
    let stop : String.Pos := ⟨lineEnd source pos.byteIdx⟩
    pos := ⟨stop.byteIdx + 1⟩
    number := number+1
    let slice : Substring := ⟨source,lineStart,stop⟩
    if let some decl := current then
      if decl.procedure.isSome && decl.body.isEmpty && (slice.trimLeft.dropPrefix? "surface ".toSubstring).isSome then
        let (physical,dest) ← match lineTokens slice with
          | ["surface","{"] => pure (false,none)
          | ["surface","->",n,"{"] => pure (false,some n)
          | ["surface","frame","{"] => pure (true,none)
          | _ => decl.header.problem "expected surface {, surface -> place {, or surface frame {"
        let firstLine := number
        let start := pos
        let mut bodyEnd := pos
        let mut closed := false
        while !source.atEnd pos do
          bodyEnd := pos
          let boundary : String.Pos := ⟨lineEnd source pos.byteIdx⟩
          pos := ⟨boundary.byteIdx + 1⟩
          number := number+1
          let line : Substring := ⟨source,bodyEnd,boundary⟩
          if line.trim == "end".toSubstring then
            closed := true
            break
        unless closed do decl.header.problem "unterminated Surface procedure"
        let body := "{\n" ++ source.extract start ⟨bodyEnd.byteIdx-1⟩
        let mut d := decl
        if physical then
          let tokens ← Surface.lexFrame path body firstLine
          if retain then frames := frames.push (d,tokens,shapes)
          else
            d := (← Surface.Frame.lower path file d tokens
              (shapes := shapes) (calls := interface.calls) (tables := tables))[0]!
        else structured := structured.push (result.declarations.size,dest,firstLine,body)
        result := { result with declarations := result.declarations.push d }
        current := none
        continue
    if current.isNone && (slice.dropPrefix? "arithmetic ".toSubstring).isSome then
      let some mode := Surface.Frame.arithmeticMode? slice
        | Surface.failAt path (Surface.Site.atPosition number 1) "S_SYNTAX" "expected arithmetic checked or wrapping"
      arithmetic := mode
      continue
    if current.isNone && (slice.dropPrefix? "import proc ".toSubstring).isSome then continue
    if current.isNone && isNamespace slice then
      qualifier ← namespacePrefix path number slice
      continue
    if current.isNone && isPlaceDeclaration slice then
      defaults ← Surface.Frame.Logical.placeTypes path number slice.toString defaults
      continue
    if current.isNone && (slice.dropPrefix? "signature ".toSubstring).isSome then
      continue
    if let some (last,after,ds) := prepared.interfaces[number]? then
      for d in ds do
        shapes := shapes.add d.words
        let expanded ← if d.words.head? == some "codes" then
            -- parseCore remaps the generated rows and their diagnostics together.
            Surface.Frame.CodeColumns.elaborate interface.codes d id
          else Surface.Frame.Interface.elaborate interface.calls d
        result := {result with declarations := result.declarations ++ expanded}
      number := last
      pos := after
      continue
    if current.isNone && logicalHead slice then
      let header := prepared.headers[number]!
      if header.declaration.words.head? == some "foreign" then
        let ds ← Surface.Frame.Interface.elaborate interface.calls header.declaration
        result := {result with declarations := result.declarations ++ ds}
        continue
      let start := pos
      let first := number + 1
      while !source.atEnd pos do
        let endPos : String.Pos := ⟨lineEnd source pos.byteIdx⟩
        let row : Substring := ⟨source,pos,endPos⟩
        if !row.trim.isEmpty && !row.front.isWhitespace && row.front != '#' then break
        pos := ⟨endPos.byteIdx+1⟩
        number := number + 1
      let group ← Surface.Frame.Logical.lower path file header (source.extract start pos) first shapes interface.calls framePlaces defaults arithmetic tables qualifier interface.codes
      result := {result with declarations := result.declarations ++ group}
      continue
    let words := if current.any (fun d => d.words.head? == some "asm") && slice.trimLeft.front == '|' then
      ["|", ((slice.trimLeft.drop 1).trimLeft).toString]
    else lineTokens slice
    if words.isEmpty then continue
    let line := { number, content := .text words, file : Line }
    if let some d := current then
      if words == ["end"] then
        result ← finishBlock result (interface.calls.nominals.coreBody d)
        current := none
      else current := some { d with body := d.body.push line }
    else
      let d := interface.calls.nominals.declaration { header := line }
      shapes := shapes.add d.words
      match d.words with
      | "foreign" :: _ | "method" :: _ =>
        let proc ← d.parseProcedure
        let d := interface.calls.nominals.declaration {d with procedure := some proc}
        result := {result with declarations := result.declarations.push d}
      | "proc" :: _ =>
        let d := {d with procedure := some (← d.parseProcedure)}
        current := some (interface.calls.nominals.declaration d)
      | "frame" :: name :: fields =>
        let places ← fields.mapM fun text => do
          let field ← SourceSlots.parse text
          let type := match field.kind with
            | .word => some "word" | .owner => some "owner" | .vacant => none
          return ({name := field.name, type, live := false} : Formal)
        framePlaces := framePlaces.insert name places
        current := some d
      | "table" :: _ | "asm" :: _ => current := some d
      | _ => result := { result with declarations := result.declarations.push d }
  if let some d := current then
    let kind := if d.words.head? == some "proc" then "procedure" else d.words.head!
    d.header.problem s!"{kind} '{d.words[1]?.getD ""}' has no 'end'"
  if retain then return (result,⟨frames,structured⟩)
  if !structured.isEmpty then
    result := {result with declarations := ← Surface.lowerFramedBodies path file result.declarations structured interface.calls}
  return (result,{})

/-- Recover Surface blocks while they still carry tokens or authored text. -/
def embeddedBodies (source file : String) (scope : FrameInterface) : Except String (Module × Embedded) := do
  let prepared ← frameHeaders source (some file) false scope.calls.nominals
  coreBodies source (some file) scope prepared true

def parseCore (source : String) (file : Option String := none) (imports : FrameInterface := {})
    (prepared? : Option FrameSource := none) : Except String Module := do
  let prepared ← match prepared? with
    | some p => pure p
    | none => if needsFrameImports source then prepareFrame source file imports.families else pure {}
  if let some expanded := prepared.expansion then
    let (m,_) ← (coreBodies expanded.source file imports prepared false).mapError (expanded.locateError file)
    return {m with declarations := m.declarations.map (locateDeclaration expanded)}
  Prod.fst <$> coreBodies source file imports prepared false

private def readAt (path : System.FilePath) (site : Option String) (action : IO α) : IO α := do
  try action catch e =>
    throw <| IO.userError ((site.map (· ++ ": ") |>.getD "") ++ s!"cannot load {path}: {e}")

abbrev Texts := List (String × String)

structure Files where
  texts : Texts := []
  dependencies : Std.HashMap String (List String) := {}
  /-- Requested paths that resolved to a different physical source or implementation. -/
  aliases : Array String := #[]
  /-- A logical Surface import closure elaborates into its owning physical Core module. -/
  surfaceModules : Std.HashMap String Surface.Frontend.LinkedModule := {}
  frames : Std.HashMap String Surface.Frame.Pending := {}
  names : Std.HashMap String FileNames := {}
  surfaceCaptures : Std.HashMap String Surface.ModuleCapture := {}
  lexicalTexts : Std.HashMap String String := {}
  preparedFrames : Std.HashMap String FrameSource := {}
  frameImports : Std.HashMap String FrameInterface := {}
  publicCalls : Surface.Frame.Callables := {}

def Files.declaredModule? (files : Files) (path : String) : Option Module :=
  files.frames[path]?.map (·.unit) <|> files.surfaceModules[path]?.map (·.unit)

/-- Include lexical dependencies once without treating them as independently linked Core modules. -/
def Files.sourceTexts (files : Files) : Texts := Id.run do
  if files.lexicalTexts.isEmpty then return files.texts
  let mut seen := Std.HashSet.ofList (files.texts.map Prod.fst)
  let mut extra := []
  for (root,_) in files.texts do
    let some capture := files.surfaceCaptures[root]? | continue
    for (_,path) in capture.logicalFiles do
      unless seen.contains path do
        extra := (path,files.lexicalTexts.get! path) :: extra
        seen := seen.insert path
  return files.texts ++ extra.reverse

/-- Rebuild tracking includes symlink names as well as their current physical destinations. -/
def Files.sourcePaths (files : Files) : Array String := Id.run do
  let mut paths := files.aliases
  for (root,_) in files.texts do
    paths := paths.push root
    let some capture := files.surfaceCaptures[root]? | continue
    let dir := (System.FilePath.mk root).parent.getD "."
    for (label,path) in capture.logicalFiles do
      paths := paths.push path
      let logical := (dir / label).toString
      if logical != path then paths := paths.push logical
  return paths

/-- Build-selected implementations retain their own canonical origin and import directory. -/
abbrev Implementations := Std.HashMap String String

private structure Snapshot extends Files where
  seen : Std.HashSet String := {}

private def Snapshot.resolve (input : Snapshot) (choices : Implementations)
    (requested : System.FilePath) (site : Option String) : IO (Snapshot × System.FilePath) := do
  let physical ← readAt requested site (Surface.ModuleGraph.overlayPath requested)
  let selected := (choices[physical.toString]?).elim physical System.FilePath.mk
  if requested == selected then return (input, selected)
  return ({input with aliases := input.aliases.push requested.toString}, selected)

def isSurface (text : String) := Id.run do
  let mut pos : String.Pos := 0
  while !text.atEnd pos do
    let c := text.get pos
    let next := text.next pos
    if c.isWhitespace then pos := next
    else if c == '#' || (c == '/' && text.get next == '/') then
      pos := ⟨lineEnd text next.byteIdx⟩
    else if c == '/' && text.get next == '*' then
      pos := text.next next
      while !text.atEnd pos && !(text.get pos == '*' && text.get (text.next pos) == '/') do pos := text.next pos
      if text.atEnd pos then return true
      pos := text.next (text.next pos)
    else
      let start := pos
      while !text.atEnd pos && (text.get pos).isAlpha do pos := text.next pos
      return text.extract start pos == "module" && !(text.get pos).isDigit && text.get pos != '_'
  return false

/-- Recognize physical and indented declarations. Incomplete scalar input
    still belongs to the scalar parser for source-local diagnostics. -/
def isPhysicalSource (text : String) : Bool :=
  Surface.Frame.isModule text || (!isSurface text && hasHeader text fun row =>
    logicalHead row || Surface.Frame.Interface.starts row || familyHead row || (row.trimRight.toString.endsWith ".vive") ||
    ["codes ","layouts ","bytefields ","record ","private record ","host ","type ","variant ","resource ",
     "proc ","private proc ","policy proc ","foreign ","private foreign ","table ","private table ",
     "frame ","method ","private method ","places:","import proc "].any
      (fun k => (row.dropPrefix? k.toSubstring).isSome))

private def lowerGraph (graph : Surface.ModuleGraph) : Except String Surface.Frontend.LinkedModule := do
  (← Surface.Frontend.admit graph).lowerLinked

/-- The pure reader handles standalone text and replay snapshots. File loading also
    supplies all lexical imports captured by the filesystem reader. -/
def parse (source : String) (file : Option String := none) : Except String Module := do
  if Surface.Frame.isModule source then
    let path := file.getD "<source>"
    let (_,frame) ← readFrameModule path source file
    return ← lowerFrame frame path
  if isSurface source then
    let path := file.getD "<source>"
    let parsed ← Surface.parseModule path source
    return (← lowerGraph (Surface.ModuleGraph.single path source parsed)).unit
  parseCore source file

/-- Resolve a dotted module relative to the lexical source root. Project
    copies of std take precedence over the bundled library. -/
private def moduleFile (path : System.FilePath) (owner : Option String) (name : String)
    (supplied : Std.HashMap String String) : IO String := do
  if name.endsWith ".vive" || name.contains '/' then return name
  let dir := path.parent.getD "."
  let mut root := dir
  if let some mod := owner then
    for part in (mod.splitOn ".").reverse.drop 1 do
      if root.fileName != some part then break
      root := root.parent.getD "."
  let file := (name.replace "." "/") ++ ".vive"
  let mut target := root / file
  if name.startsWith "std." && !supplied.contains target.toString && !(← target.pathExists) then
    if let some std ← Surface.ModuleGraph.bundledFile file then target := std
  return relativeImport target dir

private partial def visit (path : System.FilePath) (input : Snapshot) (supplied : Std.HashMap String String) (choices : Implementations)
    (site : Option String := none) : IO Snapshot := do
  if input.seen.contains path.toString then return input
  let source ← match supplied[path.toString]? with
    | some text => pure text
    | none => readAt path site do
      let data ← readRegularFile path
      let some text := String.fromUTF8? data | throw (IO.userError "source must be UTF-8")
      pure text
  let mut input := { input with seen := input.seen.insert path.toString, texts := (path.toString, source) :: input.texts }
  let follow := fun (input : Snapshot) (line : Nat) (dep : String) => do
    let target := (path.parent.getD ".") / dep
    let atLine := some s!"{path}:{line}"
    let (input, child) ← input.resolve choices target atLine
    let deps := input.dependencies.alter path.toString (fun edges => some (child.toString :: edges.getD []))
    visit child {input with dependencies := deps} supplied choices atLine
  if !input.frames.contains path.toString && (isSurface source || Surface.Frame.explicitModule source) then
    let graph ← Surface.ModuleGraph.load path none (supplied.insert path.toString source)
    let mut docs := input.lexicalTexts
    for u in graph.modules.extract 1 graph.modules.size do docs := docs.insert u.path u.source
    if graph.frames.isEmpty then
      let m ← IO.ofExcept (lowerGraph graph)
      return {input with lexicalTexts := docs, surfaceModules := input.surfaceModules.insert path.toString m,
                         surfaceCaptures := input.surfaceCaptures.insert path.toString graph.capture}
    let (_,m,_) ← IO.ofExcept (frameGraph graph)
    input := {input with frames := input.frames.insert path.toString m}
    if graph.modules.size > 1 then
      input := {input with lexicalTexts := docs, surfaceCaptures := input.surfaceCaptures.insert path.toString graph.capture}
  let frame := input.frames[path.toString]?
  for dep in fileImports source (frame.map (·.unit)) do
    let file ← moduleFile path (frame.bind (·.sourceModule)) dep.name supplied
    input ← follow input dep.line file
  return input

private abbrev FamilyMap := Std.HashMap String Surface.Frame.DeclarationFamilies

private def Files.availableFamilies (files : Files) : Except String FamilyMap := do
  let mut available : Std.HashMap String Surface.Frame.DeclarationFamilies := {}
  for (file,src) in files.texts do
    if hasHeader src (fun line => ["family ","fragment "].any fun k => (line.dropPrefix? k.toSubstring).isSome) then
      available := available.insert file (← Surface.Frame.declarationFamilies file src)
  return available

private def Files.importedFamilies (files : Files) (available : FamilyMap) (file : String) :
    Surface.Frame.DeclarationFamilies := Id.run do
  let mut families := {}
  for dep in files.dependencies.getD file [] do
    if let some defs := available[dep]? then families := defs.fold (fun m n f => m.insert n f) families
  return families

/-- Resolve nominal identities before binding calls. The saved dependency
    order also reconstructs aliases on replay without consulting the disk. -/
private def Files.bindFileNames (files : Files) : Except String Files := do
  if !files.names.isEmpty || files.frames.isEmpty then return files
  let roots := Std.HashSet.ofList (files.dependencies.toList.flatMap Prod.snd)
  let mut exported : Std.HashMap String FileNames := {}
  for (file,p) in files.frames do
    let some mod := p.sourceModule | continue
    if roots.contains file && file != files.texts.head!.1 then
      let qualifier := FileNames.modulePrefix mod
      exported := exported.insert file (FileNames.exports p.unit qualifier)
  let mut linked := files
  for (file,src) in files.texts do
    let deps := (files.dependencies.getD file []).reverse
    unless exported.contains file || deps.any (fun p => (files.declaredModule? p).isSome) do continue
    let mut names : FileNames := {}
    for decl in fileImports src (files.declaredModule? file), dep in deps do
      if let some alias := decl.alias then
        let site := s!"{file}:{decl.line}"
        if names.imports.contains alias then throw s!"{site}: duplicate import qualifier '{alias}'"
        let some unit := files.declaredModule? dep | throw s!"{site}: named import requires a Surface module"
        let provider := (exported[dep]?).getD (FileNames.exports unit "")
        names := names.includeAs provider (alias ++ ".")
        if !decl.name.endsWith ".vive" then
          unless (← Surface.Frame.moduleName dep (files.texts.lookup dep).get!) == decl.name do
            throw s!"{site}: expected module '{decl.name}'"
        let path := relativeImport dep ((System.FilePath.mk file).parent.getD ".")
        names := {names with imports := names.imports.insert alias path}
      else if let some provider := exported[dep]? then
        names := names.includeAs provider ""
    if let some own := exported[file]? then names := names.includeAs own ""
    if let some p := files.frames[file]? then
      for d in p.unit.declarations do
        if d.isPrivate || !exported.contains file then
          if let some proc := d.procedure then
            names := {names with procedures := names.procedures.erase (Targets.name proc.name)}
      let declarations := p.unit.declarations.map names.types.declaration
      let p := {p with unit := {p.unit with declarations}}
      linked := {linked with frames := linked.frames.insert file p}
    unless names.procedures.isEmpty && names.types.isEmpty && names.imports.isEmpty do
      linked := {linked with names := linked.names.insert file names}
  return linked

/-- A file sees the public declarations in its own import closure.
    A package can additionally supply explicit implementation bindings. -/
private def Files.bindFrameImports (files : Files) (focus : Option String := none)
    (seed : Surface.Frame.Callables := {}) (symbol : String → String → String := fun _ n => n)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) :
    Except String Files := do
  let files ← files.bindFileNames
  let includeValues := files.texts.length > 1 || !seed.own.isEmpty
  let callers := files.texts.filterMap fun (file,src) =>
    if includeValues || focus == some file || files.frames.contains file || needsFrameImports src includeValues then some file else none
  if callers.isEmpty then return files
  let available ← files.availableFamilies
  let mut publicCalls := ({} : Surface.Frame.Callables).publish seed
  let mut preparedFrames := {}
  let mut headers : Std.HashMap String FrameInterface := {}
  let mut codeGroups : CodeOrigins := {}
  for (file,src) in files.texts do
    let families := files.importedFamilies available file
    let mut provider : FrameInterface := {}
    if let some m := files.declaredModule? file then
      provider ← FrameInterface.ofModule m true
    else
      let localTypes := (files.names[file]?.map (·.types)).getD {}
      let nominals := localTypes.insertMany (types file)
      let prepared ← prepareFrame src (some file) families (types := nominals)
      provider := prepared.scope
      preparedFrames := preparedFrames.insert file prepared
    let rename := (files.names[file]?).elim (symbol file) fun names => (symbol file) ∘ names.symbol
    publicCalls := publicCalls.publish provider.calls rename
    codeGroups := codeGroups.addProvider file provider
    headers := headers.insert file {provider with calls := {}, families := available.getD file {}}
  publicCalls := publicCalls.bindAliases
  let mut imported := {}
  for file in callers do
    let deps := files.dependencies.getD file []
    let paths := Thunk.mk fun _ => reachableFiles files.dependencies file
    let reachable := if seed.own.isEmpty then some paths else none
    let calls := {publicCalls with directImports := (Std.HashSet.ofList deps).insert file, reachable}
    let calls := (files.names[file]?).elim calls (·.calls calls)
    let env := FrameInterface.importProviders calls deps headers codeGroups paths
    imported := imported.insert file env
  return {files with frameImports := imported, preparedFrames, publicCalls}

private def captureRoots (paths : List System.FilePath) (supplied : Texts) (choices : Implementations)
    (frames : Std.HashMap String Surface.Frame.Pending := {}) : IO Files := do
  let overlay := Std.HashMap.ofList supplied.reverse
  let mut snapshot : Snapshot := {frames}
  let dir ← IO.currentDir
  for path in paths do
    let (resolved, root) ← snapshot.resolve choices (dir / path) none
    snapshot ← visit root resolved overlay choices
  return {snapshot.toFiles with texts := snapshot.texts.reverse}

/-- Keep canonical origins and source order, even around an import cycle. -/
def loadRoots (paths : List System.FilePath) (supplied : Texts := []) (choices : Implementations := {})
    (frames : Std.HashMap String Surface.Frame.Pending := {}) (seed : Surface.Frame.Callables := {})
    (symbol : String → String → String := fun _ n => n)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) : IO Files := do
  let files ← captureRoots paths supplied choices frames
  IO.ofExcept (files.bindFrameImports none seed symbol types)

/-- A mixed package binds explicit raw declarations before replacing its
    `implements` headers from the shared interface. Only template expansion
    requires reading a file import closure during this step. -/
def declarationHeaders (sources : Texts) (choices : Implementations) :
    IO (Std.HashMap String Surface.Frame.Callables) := do
  let roots := sources.filterMap fun (file,src) =>
    if hasHeader src familyHead then some (System.FilePath.mk file) else none
  let files ← if roots.isEmpty then pure ({} : Files) else captureRoots roots sources choices
  let families ← IO.ofExcept files.availableFamilies
  let mut result := {}
  for (file,src) in sources do
    let h ← IO.ofExcept (prepareFrame src (some file) (files.importedFamilies families file) true)
    result := result.insert file h.scope.calls
  return result


def load (path : System.FilePath) (supplied : Texts := []) (choices : Implementations := {}) :=
  loadRoots [path] supplied choices

/-- Re-admit captured Surface files against their original lexical import maps. No filesystem
    lookup is needed, even if a dependency used a symlink or the sources have since moved. -/
def Files.restore (files : Files) (captures : Array (String × Surface.ModuleCapture)) : Except String Files := do
  let mut result := files
  let mut docs := files.lexicalTexts
  let captured := Std.HashSet.ofList (captures.toList.map Prod.fst)
  for (path,text) in files.texts do
    if !captured.contains path && Surface.Frame.isModule text then
      let (_,frame) ← readFrameModule path text (some path)
      result := {result with frames := result.frames.insert path frame}
    if !captures.isEmpty then docs := docs.insert path text
  for (root,c) in captures do
    let graph ← Surface.ModuleGraph.restore c docs
    result := {result with surfaceCaptures := result.surfaceCaptures.insert root c}
    if graph.frames.isEmpty then
      let m ← lowerGraph graph
      result := {result with surfaceModules := result.surfaceModules.insert root m}
    else
      let (_,m,_) ← frameGraph graph
      result := {result with frames := result.frames.insert root m}
  result.bindFrameImports

/-- Preserve logical package origins when relabeling an already admitted module. -/
def Files.moduleAt (files : Files) (path text : String) (origin : Option String := none) : Except String Module := do
  let m ← match files.frames[path]? with
    | some frame => lowerFrame frame path (files.frameImports.getD path {})
    | none =>
      if let some linked := files.surfaceModules[path]? then pure linked.unit
      else if let some imports := files.frameImports[path]? then
        parseCore text (some path) imports files.preparedFrames[path]?
      else parse text (some path)
  if origin.isNone then
    if let some env := files.frameImports[path]? then
      let own := (files.preparedFrames[path]?.map (·.scope.calls)).getD {}
      let calls := env.calls.withLocals own
      for d in m.declarations do
        for ln in d.body do
          for target in Targets.ofInstruction ln.content do
            if let some reason := calls.missingImport? target then ln.problem reason
  let m := (files.names[path]?).elim m (·.link m)
  let m := {m with dependencies := files.dependencies[path]?.getD []}
  let some label := origin | return m
  let locate := fun (l : Line) => if l.file == some path then {l with file := some label} else l
  return {m with file := some label, declarations := m.declarations.map fun d =>
    {d with header := locate d.header, body := d.body.map locate}}

def Files.modules (files : Files) : Except String (List Module) :=
  match files.texts with
  | [] => pure []
  | [(path,text)] => return [← files.moduleAt path text]
  | (path,text)::rest =>
    let tasks := rest.map fun (p,t) => Task.spawn fun _ => files.moduleAt p t
    return (← files.moduleAt path text) :: (← tasks.mapM (·.get))

/-- Inspect the caller's lexical interface before lowering its implementation.
    Keep the defining scope even when a declaration originates in a template. -/
def Files.callScope (files : Files) (path : String) : Except String Surface.Frame.Callables := do
  let files ← if files.frameImports.contains path then pure files
    else files.bindFrameImports (some path)
  let imports := files.frameImports.getD path {}
  let declared ← match files.declaredModule? path with
    | some m => FrameInterface.ofModule m
    | none => pure files.preparedFrames[path]!.scope
  return imports.calls.withLocals declared.calls

end Vive.Source
