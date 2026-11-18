-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Framed
import Vive.Surface.Frame.Module
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Family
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
  ["static for ","family ","fragment ","instantiate "].any (fun k => (s.dropPrefix? k.toSubstring).isSome) ||
    (s.front.isWhitespace && (s.trimLeft.dropPrefix? "expand ".toSubstring).isSome)
private def hasLogical (s : String) := hasHeader s (fun row => logicalHead row || familyHead row)

private def expand (file : Option String) (source : String) (families : Surface.Frame.DeclarationFamilies := {}) : Except String (Option Surface.Frame.Expansion) :=
  if hasHeader source familyHead then Surface.Frame.expandFamilies (file.getD "<source>") source families else pure none

/-- The lexical interface needed to elaborate a logical procedure. Types and
    call modes come from the same captured sources, including package replay. -/
structure FrameInterface where
  calls : Surface.Frame.Callables := {}
  shapes : Surface.Frame.RecordShapes := {}
  tables : Surface.Frame.Tables := {}
  families : Surface.Frame.DeclarationFamilies := {}
  deriving Inhabited

private def FrameInterface.includeProvider (env provider : FrameInterface) : FrameInterface :=
  {calls := provider.calls.fold (fun m n c => m.insert n c) env.calls,
   shapes := provider.shapes.fold (fun m n s => m.insert n s) env.shapes,
   tables := provider.tables.fold (fun m n rows => m.insert n rows) env.tables,
   families := provider.families.fold (fun m n f => m.insert n f) env.families}

private def privateDefaults (defaults : Surface.Frame.PlaceTypes)
    (overlays : Std.HashMap Nat Surface.Frame.PlaceTypes) (line : Nat) : Surface.Frame.PlaceTypes :=
  match overlays[line]? with
  | none => defaults
  | some inferred => {defaults with named := inferred.named.fold (fun m n ty => m.insert n ty) defaults.named}

private def frameHeaders (source : String) (file : Option String) (exportedOnly := false)
    (privateTypes : Std.HashMap Nat Surface.Frame.PlaceTypes := {}) : Except String FrameInterface := do
  let mut shapes := {}
  let mut tables := {}
  let mut calls := {}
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
    if isNamespace slice then
      qualifier ← namespacePrefix (file.getD "<source>") line slice
      continue
    if exportedOnly && ["private ","extern "].any (fun k => (slice.dropPrefix? k.toSubstring).isSome) then continue
    if exportedOnly && ["record ","mobile record ","variant ","mobile variant ","type ","host "].any
        (fun k => (slice.dropPrefix? k.toSubstring).isSome) then
      shapes := Surface.Frame.RecordShapes.add shapes (lineTokens slice)
    else if ["table ","private table "].any (fun k => (slice.dropPrefix? k.toSubstring).isSome) then
      let raw := lineTokens slice
      match (if raw.head? == some "private" then raw.drop 1 else raw) with
      | ["table",n,_] => tables := tables.insert n none
      | ["table",n,_,"offsets",offsets,_] => tables := (tables.insert n (some offsets)).insert offsets none
      | _ => pure ()
    else if isPlaceDeclaration slice then
      defaults ← Surface.Frame.Logical.placeTypes (file.getD "<source>") line slice.toString defaults
    else if (slice.dropPrefix? "signature ".toSubstring).isSome then
      let (n,sig) ← Surface.Frame.Logical.signature (file.getD "<source>") line slice.toString defaults
      signatures := signatures.insert n sig
    else if logicalHead slice then
      let h ← Surface.Frame.Logical.header (file.getD "<source>") file line slice.toString signatures (privateDefaults defaults privateTypes line) qualifier
      let p := h.declaration.procedure.get!
      let d ← Core.declaredProc p.name
      calls := calls.insert d.name ⟨d.params,p.frame,some ((h.inputs.filter (·.mode == "edit")).map (·.name)),(h.inputs.filter (·.mode == "take")).map (·.name),some (h.outputs.map (·.name))⟩
    else if (slice.dropPrefix? "private ambient ".toSubstring).isSome then
      let "private" :: "ambient" :: name :: spelling :: expr := lineTokens slice | continue
      let op ← (Ambient.operation spelling expr).mapError fun msg => s!"{file.getD "<source>"}:{line}: {msg}"
      let frame ← Signature.parse (← Ambient.signature op)
      calls := calls.insert name ⟨[],frame,some [],[],some op.outputNames⟩
    else if ["proc ","private proc ","policy proc ","foreign ","private foreign "].any
        (fun k => (slice.dropPrefix? k.toSubstring).isSome) then
      let header : Line := ⟨line,lineTokens slice,file,1⟩
      let proc ← Declaration.parseProcedure {header}
      let d ← Core.declaredProc proc.name
      calls := calls.insert d.name ⟨d.params,proc.frame,none,[],none⟩
  return {calls, shapes, tables}

/-- Offset zero begins the first row. Each endpoint counts elements of the
    declared width, including every decoded byte of a u8 string. -/
private def finishBlock (result : Module) (d : Declaration) : Except String Module := do
  let ["table",name,width,"offsets",index,indexWidth] := d.words |
    return {result with declarations := result.declarations.push d}
  let mut count := 0
  let mut endpoints := #[{d.header with words := ["0"]}]
  for row in d.body do
    for item in row.words do
      if width == "u8" && item.startsWith "\"" then
        let bytes ← (Core.ByteLiterals.decode item).mapError fun msg => s!"{row.location}: {msg}"
        count := count + bytes.size
      else count := count + 1
    endpoints := endpoints.push {row with words := [toString count]}
  let header := fun n w => {d.header with words := (if d.isPrivate then ["private"] else []) ++ ["table",n,w]}
  let tables := result.declarations.push {d with header := header name width}
  return {result with declarations := tables.push {header := header index indexWidth, body := endpoints}}

private def parseCoreBody (source : String) (file : Option String := none) (imports : FrameInterface := {}) : Except String Module := do
  let path := file.getD "<source>"
  let privateTypes ← if hasHeader source (fun row => (row.dropPrefix? "private fn ".toSubstring).isSome) then
    PrivateTypes.infer path source else pure {}
  let interface ← if hasLogical source then imports.includeProvider <$> frameHeaders source file false privateTypes else pure imports
  let mut result : Module := { file }
  let mut shapes := imports.shapes
  let mut framePlaces : Std.HashMap String (List Formal) := {}
  let mut arithmetic := Surface.Frame.WordArithmetic.checked
  let mut signatures : Surface.Frame.Logical.Signatures := {}
  let mut defaults : Surface.Frame.PlaceTypes := {}
  let mut qualifier := ""
  let mut current : Option Declaration := none
  let mut pos : String.Pos := 0
  let mut number := 0
  let mut structured : Array (Nat × Option String × Nat × String) := #[]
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
          d := {d with body := ← Surface.Frame.lower path file d.procedure.get!.frame (← Surface.lexFrame path body firstLine)}
        else structured := structured.push (result.declarations.size,dest,firstLine,body)
        result := { result with declarations := result.declarations.push d }
        current := none
        continue
    if current.isNone && (slice.dropPrefix? "arithmetic ".toSubstring).isSome then
      arithmetic ← match lineTokens slice with
        | ["arithmetic", "checked"] => pure .checked
        | ["arithmetic", "wrapping"] => pure .wrapping
        | _ => Surface.failAt path (Surface.Site.atPosition number 1) "S_SYNTAX" "expected arithmetic checked or wrapping"
      continue
    if current.isNone && isNamespace slice then
      qualifier ← namespacePrefix path number slice
      continue
    if current.isNone && isPlaceDeclaration slice then
      defaults ← Surface.Frame.Logical.placeTypes path number slice.toString defaults
      continue
    if current.isNone && (slice.dropPrefix? "signature ".toSubstring).isSome then
      let (n,sig) ← Surface.Frame.Logical.signature path number slice.toString defaults
      if signatures.contains n then Surface.failAt path (Surface.Site.atPosition number 1) "S_SIGNATURE" s!"duplicate signature '{n}'"
      signatures := signatures.insert n sig
      continue
    if current.isNone && logicalHead slice then
      let header ← Surface.Frame.Logical.header path file number slice.toString signatures (privateDefaults defaults privateTypes number) qualifier
      if header.declaration.words.head? == some "foreign" then
        result := {result with declarations := result.declarations.push header.declaration}
        continue
      let start := pos
      let first := number + 1
      while !source.atEnd pos do
        let endPos : String.Pos := ⟨lineEnd source pos.byteIdx⟩
        let row : Substring := ⟨source,pos,endPos⟩
        if !row.trim.isEmpty && !row.front.isWhitespace && row.front != '#' then break
        pos := ⟨endPos.byteIdx+1⟩
        number := number + 1
      let d ← Surface.Frame.Logical.lower path file header (source.extract start pos) first shapes interface.calls framePlaces defaults arithmetic interface.tables qualifier
      result := {result with declarations := result.declarations.push d}
      continue
    let words := if current.any (fun d => d.words.head? == some "asm") && slice.trimLeft.front == '|' then
      ["|", ((slice.trimLeft.drop 1).trimLeft).toString]
    else lineTokens slice
    if words.isEmpty then continue
    let line := { number, words, file : Line }
    if let some d := current then
      if words == ["end"] then
        result ← finishBlock result d
        current := none
      else current := some { d with body := d.body.push line }
    else
      let d : Declaration := { header := line }
      shapes := shapes.add words
      match d.words with
      | "foreign" :: _ =>
        let proc ← d.parseProcedure
        result := {result with declarations := result.declarations.push {d with procedure := some proc}}
      | "proc" :: _ =>
        current := some {d with procedure := some (← d.parseProcedure)}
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
  if !structured.isEmpty then
    result := {result with declarations := ← Surface.lowerFramedBodies path file result.declarations structured}
  return result

private def parseCore (source : String) (file : Option String := none) (imports : FrameInterface := {}) : Except String Module := do
  -- Leave existing source on the streaming parser unless it declares a family.
  if let some expanded ← expand file source imports.families then
    let m ← parseCoreBody expanded.source file imports
    let locate := fun (line : Line) => match expanded.templates[line.number-1]? with
      | some (template,n) => {line with file := some template, number := n}
      | none => {line with number := expanded.origins[line.number-1]?.getD line.number}
    return {m with declarations := m.declarations.map fun d =>
      {d with header := locate d.header, body := d.body.map locate}}
  parseCoreBody source file imports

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
  surfaceModules : Std.HashMap String Module := {}
  surfaceCaptures : Std.HashMap String Surface.ModuleCapture := {}
  lexicalTexts : Std.HashMap String String := {}
  frameImports : Std.HashMap String FrameInterface := {}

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

private def isSurface (text : String) := Id.run do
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

private def lowerGraph (graph : Surface.ModuleGraph) : Except String Module := do
  (← Surface.Frontend.admit graph).lowerModule

/-- The pure reader handles standalone text and replay snapshots. File loading also
    supplies all lexical imports captured by the filesystem reader. -/
def parse (source : String) (file : Option String := none) : Except String Module := do
  if isSurface source then
    let path := file.getD "<source>"
    let parsed ← Surface.parseModule path source
    return ← lowerGraph (Surface.ModuleGraph.single path source parsed)
  if Surface.Frame.isModule source then return ← Surface.Frame.parseModule (file.getD "<source>") source file
  parseCore source file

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
  if isSurface source then
    let graph ← Surface.ModuleGraph.load path none (supplied.insert path.toString source)
    let m ← IO.ofExcept (lowerGraph graph)
    let mut docs := input.lexicalTexts
    for u in graph.modules.extract 1 graph.modules.size do docs := docs.insert u.path u.source
    return {input with lexicalTexts := docs, surfaceModules := input.surfaceModules.insert path.toString m,
                       surfaceCaptures := input.surfaceCaptures.insert path.toString graph.capture}
  let follow := fun (input : Snapshot) (line : Nat) (dep : String) => do
    let target := (path.parent.getD ".") / dep
    let atLine := some s!"{path}:{line}"
    let (input, child) ← input.resolve choices target atLine
    let deps := input.dependencies.alter path.toString (fun edges => some (child.toString :: edges.getD []))
    visit child {input with dependencies := deps} supplied choices atLine
  if Surface.Frame.isModule source then
    let m ← IO.ofExcept <| Surface.Frame.parseModule path.toString source (some path.toString)
    input := {input with surfaceModules := input.surfaceModules.insert path.toString m}
    for d in m.declarations do
      if let ["import", dep] := d.words then
        if dep.endsWith ".vive" || dep.contains '/' then input ← follow input d.header.number dep
    return input
  let mut start : String.Pos := 0
  let mut number := 1
  while !source.atEnd start do
    let stop : String.Pos := ⟨lineEnd source start.byteIdx⟩
    let line : Substring := ⟨source, start, stop⟩
    if (line.trimLeft.dropPrefix? "import".toSubstring).isSome then
      if let ["import", dep] := lineTokens line then
        if dep.endsWith ".vive" || dep.contains '/' then
          input ← follow input number dep
    if source.atEnd stop then break
    start := source.next stop
    number := number + 1
  return input

/-- Resolve logical calls and open record fields from the dependency snapshot used for
    checking and package replay. Source locations follow the provider. -/
private def Files.bindFrameImports (files : Files) : Except String Files := do
  let texts := files.texts
  let mut imported := {}
  if texts.any (fun (_,s) => hasLogical s) then
    let sources := Std.HashMap.ofList texts
    let mut available : Std.HashMap String Surface.Frame.DeclarationFamilies := {}
    for (file,src) in texts do
      if hasHeader src (fun line => ["family ","fragment "].any fun k => (line.dropPrefix? k.toSubstring).isSome) then
        available := available.insert file (← Surface.Frame.declarationFamilies file src)
    let importedFamilies := fun (file : String) => Id.run do
      let mut fs := {}
      for dep in files.dependencies[file]?.getD [] do
        if let some definitions := available[dep]? then fs := definitions.fold (fun m n f => m.insert n f) fs
      return fs
    let mut headers : Std.HashMap String FrameInterface := {}
    for (file,s) in texts do
      unless hasLogical s do continue
      let mut env : FrameInterface := {}
      for dep in files.dependencies[file]?.getD [] do
        let provider ← match headers[dep]? with
          | some cs => pure cs
          | none => do
            let src := sources.getD dep ""
            let src := (← expand (some dep) src (importedFamilies dep)).map (·.source) |>.getD src
            let cs ← frameHeaders src (some dep) true
            let cs := {cs with families := available.getD dep {}}
            headers := headers.insert dep cs
            pure cs
        env := env.includeProvider provider
      imported := imported.insert file env
  return {files with frameImports := imported}

/-- Keep canonical origins and source order, even around an import cycle. -/
def loadRoots (paths : List System.FilePath) (supplied : Texts := []) (choices : Implementations := {}) : IO Files := do
  let overlay := Std.HashMap.ofList supplied.reverse
  let mut snapshot : Snapshot := {}
  let dir ← IO.currentDir
  for path in paths do
    let (resolved, root) ← snapshot.resolve choices (dir / path) none
    snapshot ← visit root resolved overlay choices
  IO.ofExcept <| ({snapshot.toFiles with texts := snapshot.texts.reverse} : Files).bindFrameImports

def load (path : System.FilePath) (supplied : Texts := []) (choices : Implementations := {}) :=
  loadRoots [path] supplied choices

/-- Re-admit captured Surface files against their original lexical import maps. No filesystem
    lookup is needed, even if a dependency used a symlink or the sources have since moved. -/
def Files.restore (files : Files) (captures : Array (String × Surface.ModuleCapture)) : Except String Files := do
  let files ← files.bindFrameImports
  if captures.isEmpty then return files
  let mut docs := files.lexicalTexts
  for (p,t) in files.texts do docs := docs.insert p t
  let mut result := files
  for (root,c) in captures do
    let m ← lowerGraph (← Surface.ModuleGraph.restore c docs)
    result := {result with surfaceModules := result.surfaceModules.insert root m,
                           surfaceCaptures := result.surfaceCaptures.insert root c}
  return result

/-- Preserve logical package origins when relabeling an already admitted module. -/
def Files.moduleAt (files : Files) (path text : String) (origin : Option String := none) : Except String Module := do
  let label := origin.getD path
  let m ← match files.surfaceModules[path]? with
    | some m =>
      let locate := fun (l : Line) => if l.file == some path then {l with file := some label} else l
      pure {m with file := some label, declarations := m.declarations.map fun d =>
        {d with header := locate d.header, body := d.body.map locate}}
    | none => if let some imports := files.frameImports[path]? then parseCore text (some label) imports else parse text (some label)
  return {m with dependencies := files.dependencies[path]?.getD []}

def Files.modules (files : Files) : Except String (List Module) :=
  match files.texts with
  | [] => pure []
  | [(path,text)] => return [← files.moduleAt path text]
  | (path,text)::rest =>
    let tasks := rest.map fun (p,t) => Task.spawn fun _ => files.moduleAt p t
    return (← files.moduleAt path text) :: (← tasks.mapM (·.get))

end Vive.Source
