-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.IOOrder
import Vive.Source.Module.Values
import Vive.Surface.ModuleGraph.Providers

/-! The public source loader captures physical and lexical imports, then
    binds their interfaces. Replay uses the same binder on saved sources. -/
namespace Vive.Source

def readAt (path : System.FilePath) (site : Option String) (action : IO α) : IO α := do
  try action catch e =>
    throw <| IO.userError ((site.map (· ++ ": ") |>.getD "") ++ s!"cannot load {path}: {e}")

structure ImportContext where
  site : Option String := none
  providers : List System.FilePath := []
  /-- An earlier import can need a later provider group before its own row is visited. -/
  origins : List (String × String) := []

structure Snapshot extends Files where
  /-- Only explicit selections and paths reached with distinct selections need tracking. -/
  inherited : Std.HashMap String (List System.FilePath) := {}
  revisits : List (String × ImportContext) := []
  seen : Std.HashSet String := {}
  /-- A command may already have parsed its first root and lexical imports. -/
  entryGraph? : Option Surface.ModuleGraph := none
  /-- Authored value contracts for the first root, before lowering to frames. -/
  entryValues? : Option Surface.Frontend := none
  /-- Editor queries can retain the admitted value functions of every physical root. -/
  frontends? : Option (Std.HashMap String Surface.Frontend) := none

def Snapshot.resolve (input : Snapshot) (choices : Implementations)
    (requested : System.FilePath) (site : Option String) (bundled : Option Surface.ModuleGraph.ResolvedFile := none) :
    IO (Snapshot × System.FilePath) := do
  let physical ← bundled.elim (readAt requested site (Surface.ModuleGraph.overlayPath requested))
    (fun file => pure (System.FilePath.mk file.path))
  let selected := (choices[physical.toString]?).elim physical System.FilePath.mk
  if requested == selected then return (input, selected)
  let aliases := input.aliases.push (requested.toString,selected.toString)
  return ({input with aliases := bundled.elim aliases (fun file => file.record aliases selected.toString)}, selected)

/-- The library label and requested path before any bundled fallback.
    Dotted names resolve from the module root, paths from beside the caller. -/
def importPath (path : System.FilePath) (owner : Option String) (name : String) :
    String × System.FilePath := Id.run do
  let dir := path.parent.getD "."
  if FileImport.isPath name then
    let label := PathLiteral.fileName name
    return (label,dir / label)
  let label := name.replace "." "/" ++ ".vive"
  return (label,moduleRoot dir owner / label)

def Snapshot.fetch (path : System.FilePath) (supplied : Std.HashMap String String) (site : Option String) : IO String :=
  match supplied[path.toString]? with
  | some text => pure text
  | none => readAt path site do
    let data ← readRegularFile path
    let some text := String.fromUTF8? data | throw (IO.userError "source must be UTF-8")
    pure text

def Snapshot.withImports (s : Snapshot) (path : String) (graph : Surface.ModuleGraph) : Snapshot :=
  let docs := graph.modules.foldl (fun docs u => docs.insert u.path u.source) s.lexicalTexts 1
  {s with lexicalTexts := docs,surfaceCaptures := s.surfaceCaptures.insert path graph.capture,
          aliases := s.aliases ++ graph.libraryAliases}

structure Dependencies where
  imports : Array FileImport
  values : Option Surface.ModuleGraph
  scope : ImportContext

private def providerImports (paths : List System.FilePath) : Array FileImport :=
  paths.toArray.map fun file => ⟨file.toString,none,1,.provider⟩

private def ImportContext.physical (context : ImportContext) (path : System.FilePath) (input : Snapshot)
    (source : String) (supplied : Std.HashMap String String) : IO (Array FileImport × ImportContext) := do
  let imports := fileImports source (input.frames[path.toString]?.map (·.unit))
  let group := (imports.filter (·.kind == .provider)).toList
  let imports := if context.site.isNone then imports ++ providerImports context.providers else imports
  if group.isEmpty then return (imports,context)
  let names := group.map fun dep => System.FilePath.mk dep.name
  let roots ← Surface.ModuleGraph.providerPaths names supplied (path.parent.getD ".")
  let origins := roots.zipWith (fun root dep => (root.toString,s!"{path}:{dep.line}")) group
  return (imports,{context with providers := context.providers ++ roots, origins := origins ++ context.origins})

/-- An implementation resolves its own imports. Preserve the group site if
    a client first loads the implementation on behalf of an ancestor. -/
private def ImportContext.child (scope : ImportContext) (path : System.FilePath) (dep : FileImport) : ImportContext :=
  let site := some s!"{path}:{dep.line}"
  if dep.kind == .provider then {site := scope.origins.lookup dep.name <|> site}
  else {scope with site}

/-- A brace module has already visited its lexical imports. Visit the
    providers they selected before lowering that graph. -/
def Snapshot.parseImports (path : System.FilePath) (base : Snapshot) (source : String)
    (supplied : Std.HashMap String String) (context : ImportContext) : IO (Snapshot × Dependencies) := do
  let mut input := base
  if !input.frames.contains path.toString && Surface.Preamble.present source then
    let graph ← match input.entryGraph? with
      | some graph => pure graph
      | none =>
        let project := if context.site.isSome then
          some (moduleRoot (path.parent.getD ".") (some (Surface.Frame.moduleName path.toString source)))
          else none
        Surface.ModuleGraph.load path none (supplied.insert path.toString source) (project := project)
    input := {input with entryGraph? := none}
    let pending? := if graph.frames.isEmpty then none else some (frameRoot graph)
    if let some pending := pending? then
      input := {input with frames := input.frames.insert path.toString pending}
    if graph.frames.isEmpty || graph.modules.size > 1 || !context.providers.isEmpty then
      input := input.withImports path.toString graph
    if graph.checksValues then
      let roots ← graph.selectProviders context.providers
      let imports := graphImports graph pending? ++ providerImports roots
      let localImports := input.localImports && imports.all (fun dep => siblingFile dep.name)
      return ({input with localImports},⟨imports,some graph,context⟩)
  let (imports,scope) ← context.physical path input source supplied
  let localImports := input.localImports && imports.all (fun dep => siblingFile dep.name)
  return ({input with localImports},⟨imports,none,scope⟩)

open scoped Vive.Analysis.IOOrder in
def Snapshot.collect (path : System.FilePath) (prior : Snapshot) (supplied : Std.HashMap String String) (choices : Implementations)
    (context : ImportContext := {}) : IO Snapshot := do
  if prior.seen.contains path.toString then
    let revisits := if prior.inherited.getD path.toString [] == context.providers then prior.revisits
      else (path.toString,context) :: prior.revisits
    return {prior with revisits}
  let source ← Snapshot.fetch path supplied context.site
  let base := {prior with seen := prior.seen.insert path.toString, texts := (path.toString, source) :: prior.texts}
  let (initial,⟨imports,values,scope⟩) ← Snapshot.parseImports path base source supplied context
  let frame := initial.frames[path.toString]?
  let mut input := {initial with inherited :=
    if context.providers.isEmpty then initial.inherited else initial.inherited.insert path.toString context.providers}
  for dep in imports do
    let request := importPath path (frame.bind (·.sourceModule)) dep.name
    let bundled ← Surface.ModuleGraph.bundledFile request.1 request.2 supplied (!FileImport.isPath dep.name)
    let inherited := scope.child path dep
    let (resolved,child) ← input.resolve choices request.2 inherited.site bundled
    let deps := resolved.dependencies.alter path.toString (fun edges => some (child.toString :: edges.getD []))
    input ← Snapshot.collect child {resolved with dependencies := deps} supplied choices inherited
  if let some graph := values then
    let files := if imports.isEmpty then input.toFiles else {input.toFiles with texts := input.texts.reverse}
    if graph.frames.isEmpty then
      let (m,front) ← IO.ofExcept (files.lowerValues graph)
      let frontends? := input.frontends?.map (·.insert path.toString front)
      return {input with surfaceModules := input.surfaceModules.insert path.toString m,frontends?}
    let (_,m,front) ← IO.ofExcept (files.admitFrame graph)
    let entryValues? := if prior.texts.isEmpty then front else input.entryValues?
    let frontends? := input.frontends?.map fun fs => front.elim fs (fs.insert path.toString)
    return {input with frames := input.frames.insert path.toString m,entryValues?,frontends?}
  return input
partial_fixpoint

/-- One physical declaration has one provider selection. Follow alternate
    routes through the completed import graph, including cycles. Provider
    implementations own their imports and never inherit a client's selection. -/
private def Snapshot.checkProviders (s : Snapshot) (choices : Implementations) : IO Unit := do
  if s.revisits.isEmpty then return
  let docs := s.lexicalTexts.insertMany s.texts
  let mut pending := s.revisits.reverse
  let mut seen : Std.HashSet (String × List String) := {}
  repeat
    let (file,context) :: rest := pending | break
    pending := rest
    let key := (file,context.providers.map (·.toString))
    if s.inherited.getD file [] == context.providers || seen.contains key then continue
    seen := seen.insert key
    let text := docs[file]!
    let graph? ← match s.surfaceCaptures[file]? with
      | some c => pure (some (← IO.ofExcept (Surface.ModuleGraph.restore c docs)))
      | none =>
        if !Surface.Preamble.present text then pure none else do
          let (_,_,front) ← IO.ofExcept (frameWithValues file text (some file))
          pure (front.map (·.graph))
    if let some graph := graph? then
      if graph.checksValues then
        let selected := (s.providerRoots file (graphImports graph).size).eraseDups
        let roots ← graph.selectProviders context.providers
        let requested ← roots.mapM fun path => do
          let (_,physical) ← s.resolve choices path context.site
          return physical.toString
        if requested.eraseDups != selected then
          let source := context.site.getD file
          throw (IO.userError s!"{source}: conflicting providers for '{file}' ({selected} and {requested}). Use the same provider selection on both import paths.")
        if graph.frames.isEmpty then continue
    let edges := s.importsAt file text
    let own := edges.filterMap fun (dep,path) => if dep.kind == .provider then some (System.FilePath.mk path) else none
    let providers := (context.providers ++ own.toList).eraseDups
    for (dep,path) in edges.reverse do
      if dep.kind != .provider then pending := (path,{context with providers}) :: pending

def Snapshot.visit (path : System.FilePath) (prior : Snapshot) (supplied : Std.HashMap String String) (choices : Implementations)
    (context : ImportContext := {}) : IO Snapshot := do
  let input ← Snapshot.collect path prior supplied choices context
  input.checkProviders choices
  return input

def Snapshot.capture (paths : List System.FilePath) (supplied : Texts) (choices : Implementations)
    (initial : Snapshot := {}) (providers : List System.FilePath := []) : IO Snapshot := do
  let overlay := Std.HashMap.ofList supplied.reverse
  let mut snapshot := initial
  let dir ← IO.currentDir
  for path in paths do
    let (resolved, root) ← snapshot.resolve choices (dir / path) none
    snapshot ← Snapshot.visit root resolved overlay choices {providers}
  return {snapshot with texts := snapshot.texts.reverse}

def captureRoots (paths : List System.FilePath) (supplied : Texts) (choices : Implementations)
    (frames : Std.HashMap String Surface.Frame.Pending := {}) : IO Files := do
  return (← Snapshot.capture paths supplied choices {frames}).toFiles

/-- Keep canonical origins and source order, even around an import cycle. -/
def loadRoots (paths : List System.FilePath) (supplied : Texts := []) (choices : Implementations := {})
    (frames : Std.HashMap String Surface.Frame.Pending := {}) (seed : Surface.Frame.Callables := {})
    (symbol : String → String → String := fun _ n => n)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) : IO Files := do
  let files ← captureRoots paths supplied choices frames
  IO.ofExcept (files.bindFrameImports none seed symbol types)

/-- File commands and the editor share one capture. A braced entry
    retains its value contracts and the graph already read by the caller. -/
def loadEntry (path : System.FilePath) (supplied : Texts) (graph : Option Surface.ModuleGraph)
    (providers : List System.FilePath := []) : IO (Files × Option Surface.Frontend) := do
  let snap ← Snapshot.capture [path] supplied {} {entryGraph? := graph} providers
  return (← IO.ofExcept snap.toFiles.bindFrameImports,graph.bind fun _ => snap.entryValues?)

/-- Module aliases live in the manifest. Leave their rows for the logical
    reader and traverse only file imports in the provisional header graph. -/
private def physicalImports (source : String) (modules : Std.HashSet String) : String × Bool :=
  let deps := fileImports source none
  let skip := Std.HashSet.ofList ((deps.filter (modules.contains ·.name)).toList.map (·.line))
  let raw := if skip.isEmpty then source else
    "\n".intercalate ((source.splitOn "\n").zipIdx.map fun (row,i) => if skip.contains (i+1) then "" else row)
  (raw, deps.any fun dep => !modules.contains dep.name)

/-- A mixed package binds explicit raw declarations before replacing its
    `implements` headers from the shared interface. Imported input groups
    contribute the same typed slots in this pass and in the body reader. -/
def declarationHeaders (sources : Texts) (choices : Implementations) (overlay : Std.HashMap String String)
    (templates : Surface.Frame.DeclarationFamilies := {}) (modules : Std.HashSet String := {}) :
    IO (Std.HashMap String Surface.Frame.Callables) := do
  let mut roots := []
  -- The capture prefers earlier entries. Mask manifest imports in the
  -- roots while keeping unsaved versions of their physical dependencies.
  let mut supplied := overlay.toList
  for (file,src) in sources.reverse do
    let (text,imports) := physicalImports src modules
    supplied := (file,text)::supplied
    if imports || Rows.any src familyHead then roots := System.FilePath.mk file :: roots
  let files ← if roots.isEmpty then pure ({} : Files) else captureRoots roots supplied choices
  let files ← IO.ofExcept files.bindFileNames
  let families ← IO.ofExcept files.availableFamilies
  let plan ← IO.ofExcept (files.planHeaders families (files.texts.map Prod.fst) templates)
  let expanded := Std.HashMap.ofList (plan.sources.map fun input => (input.file,input))
  let mut result := {}
  for (file,src) in sources do
    let bindings : HeaderBindings := {inputs? := (plan.bindings file).inputs?}
    -- Masking a manifest import can change the text used for discovery.
    let h ← IO.ofExcept <| match expanded[file]?.filter (·.source == src) with
      | some input => input.headers true bindings
      | none => prepareFrame src (some file) (plan.templates file) true bindings (plan.codes file)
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
      let (_,frame,_) ← frameWithValues path text (some path)
      result := {result with frames := result.frames.insert path frame}
    if !captures.isEmpty then docs := docs.insert path text
  for (root,c) in captures do
    let graph ← Surface.ModuleGraph.restore c docs
    result := {result with surfaceCaptures := result.surfaceCaptures.insert root c}
    if graph.frames.isEmpty then
      let (m,_) ← result.lowerValues graph
      result := {result with surfaceModules := result.surfaceModules.insert root m}
    else
      let (_,m,_) ← result.admitFrame graph
      result := {result with frames := result.frames.insert root m}
  result.bindFrameImports

end Vive.Source
