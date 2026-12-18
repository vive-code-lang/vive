-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.IOOrder
import Vive.Source.Module.Binding
import Vive.Source.Module.Reader
import Vive.Surface.ModuleGraph.Providers

/-! Capture each imported file once, then bind its lexical interface. -/
namespace Vive.Source

def readAt (path : System.FilePath) (site : Option String) (action : IO α) : IO α := do
  try action catch e =>
    let origin := site.getD (importSite path.toString 1)
    throw <| IO.userError s!"{origin}: cannot load {path}: {e}"

structure ImportContext where
  site : Option String := none
  providers : List System.FilePath := []

structure Snapshot extends Files where
  localImports := true
  seen : Std.HashSet String := {}
  /-- Resolve the installation on the first standard import in this capture. -/
  library? : Option System.FilePath := none

def Snapshot.resolve (input : Snapshot) (choices : Implementations)
    (requested : System.FilePath) (site : Option String) (bundled : Option Surface.ModuleGraph.ResolvedFile := none) :
    IO (Snapshot × System.FilePath) := do
  let physical ← bundled.elim (readAt requested site (Surface.ModuleGraph.overlayPath requested))
    (fun file => pure (System.FilePath.mk file.path))
  let selected := (choices[physical.toString]?).elim physical System.FilePath.mk
  if requested == selected then return (input, selected)
  let aliases := input.aliases.push (requested.toString,selected.toString)
  return ({input with aliases := bundled.elim aliases (fun file => file.record aliases selected.toString)}, selected)

/-- Quoted files resolve beside the caller. A dotted module resolves
    against the module root. The standard namespace belongs to the installation. -/
def importPath (path : System.FilePath) (owner : Option String) (dep : FileImport) :
    String × System.FilePath :=
  let dir := path.parent.getD "."
  (dep.label,(if dep.relative then dir else moduleRoot dir owner) / dep.label)

def Snapshot.fetch (path : System.FilePath) (supplied : Std.HashMap String String) (site : Option String) : IO String :=
  match supplied[path.toString]? with
  | some text => pure text
  | none => readAt path site do
    let data ← readRegularFile path
    let some text := String.fromUTF8? data | throw (IO.userError "source must be UTF-8")
    pure text

private def providerImports (paths : List System.FilePath) : Array FileImport :=
  paths.toArray.map fun file => {name := file.toString,alias := none,line := 1,kind := .provider,relative := true}

open scoped Vive.Analysis.IOOrder in
def Snapshot.visit (path : System.FilePath) (prior : Snapshot) (supplied : Std.HashMap String String) (choices : Implementations)
    (context : ImportContext := {}) : IO Snapshot := do
  if prior.seen.contains path.toString then return prior
  let raw ← Snapshot.fetch path supplied context.site
  let key := path.toString
  let source ← IO.ofExcept (Comments.read key raw)
  let preamble ← IO.ofExcept (ImportHeader.read key source)
  let imports := preamble.items ++ providerImports context.providers
  let mut input := {prior with
    seen := prior.seen.insert key, texts := (key,source) :: prior.texts,
    sourceTexts := (key,raw) :: prior.sourceTexts,
    preambles := prior.preambles.insert key preamble,
    localImports := prior.localImports && imports.all (fun dep => siblingFile dep.label)}
  for dep in imports do
    if !dep.relative && input.moduleExports.contains dep.name then
      let deps := input.dependencies.alter key fun edges => some (dep.name :: edges.getD [])
      input := {input with dependencies := deps}
      continue
    let site := some (importSite key dep.line)
    let (request,library?) ← if dep.standard then do
      let root ← input.library?.elim Surface.ModuleGraph.library pure
      pure (root / dep.label,some root)
    else pure ((importPath path preamble.owner? dep).2,input.library?)
    let (resolved,child) ← input.resolve choices request site
    let deps := resolved.dependencies.alter path.toString (fun edges => some (child.toString :: edges.getD []))
    input ← Snapshot.visit child {resolved with dependencies := deps, library?} supplied choices {site}
  return input
partial_fixpoint

def Snapshot.capture (paths : List System.FilePath) (supplied : Texts) (choices : Implementations)
    (initial : Snapshot := {}) (providers : List System.FilePath := []) : IO Snapshot := do
  let overlay := Std.HashMap.ofList supplied.reverse
  let mut snapshot := initial
  let dir ← IO.currentDir
  for path in paths do
    let (resolved, root) ← snapshot.resolve choices (dir / path) none
    snapshot ← Snapshot.visit root resolved overlay choices {providers}
  return {snapshot with texts := snapshot.texts.reverse, sourceTexts := snapshot.sourceTexts.reverse}

def captureRoots (paths : List System.FilePath) (supplied : Texts) (choices : Implementations)
    (modules : ExportIndex := {})
    (owners : Symbols := {}) (interfaces : Std.HashSet String := {}) : IO Files := do
  let moduleExports := owners.fold (fun index _ owner => index.insertIfNew owner {}) modules
  return (← Snapshot.capture paths supplied choices {moduleExports,owners,interfaces}).toFiles

/-- Bind the same source graph for ordinary file commands, typed entries
    and the editor. Replacement trials also retain their reader inputs. -/
def Files.bindEntry (files : Files) (retain : Bool)
    (seed : Surface.Frame.Callables := {}) (symbol : FileSymbols := FileSymbols.plain)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) : Except String Files :=
  files.bindFrameImports none seed symbol types (retainReaderTypes := retain)

/-- Keep canonical origins and source order, even around an import cycle. -/
def loadRoots (paths : List System.FilePath) (supplied : Texts := []) (choices : Implementations := {})
    (seed : Surface.Frame.Callables := {})
    (symbol : FileSymbols := FileSymbols.plain)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) : IO Files := do
  let files ← captureRoots paths supplied choices
  IO.ofExcept (files.bindEntry false seed symbol types)

/-- File commands and the editor share a capture, including explicit provider roots. -/
def loadEntry (path : System.FilePath) (supplied : Texts) (providers : List System.FilePath := [])
    (retainReaderTypes := false) : IO Files := do
  let snap ← Snapshot.capture [path] supplied {} {} providers
  IO.ofExcept (snap.toFiles.bindEntry retainReaderTypes)

def load (path : System.FilePath) (supplied : Texts := []) (choices : Implementations := {}) :=
  loadRoots [path] supplied choices

end Vive.Source
