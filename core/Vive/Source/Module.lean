-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.IOOrder
import Vive.Source.Module.Binding
import Vive.Source.Module.Reader
import Vive.Surface.ModuleGraph.Providers

/-! Capture each imported file once, then bind its lexical interface. -/
namespace Vive.Source

def readAt (path : System.FilePath) (site : Option String) (action : IO α) : IO α := do
  try action catch e =>
    throw <| IO.userError ((site.map (· ++ ": ") |>.getD "") ++ s!"cannot load {path}: {e}")

structure ImportContext where
  site : Option String := none
  providers : List System.FilePath := []

structure Snapshot extends Files where
  seen : Std.HashSet String := {}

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

private def providerImports (paths : List System.FilePath) : Array FileImport :=
  paths.toArray.map fun file => ⟨file.toString,none,1,.provider⟩

open scoped Vive.Analysis.IOOrder in
def Snapshot.visit (path : System.FilePath) (prior : Snapshot) (supplied : Std.HashMap String String) (choices : Implementations)
    (context : ImportContext := {}) : IO Snapshot := do
  if prior.seen.contains path.toString then return prior
  let source ← Snapshot.fetch path supplied context.site
  let frame := prior.frames[path.toString]?
  let imports := fileImports source (frame.map (·.unit)) ++ providerImports context.providers
  let mut input := {prior with seen := prior.seen.insert path.toString, texts := (path.toString, source) :: prior.texts,
                               localImports := prior.localImports && imports.all (fun dep => siblingFile dep.name)}
  for dep in imports do
    let request := importPath path (frame.bind (·.sourceModule)) dep.name
    let bundled ← Surface.ModuleGraph.bundledFile request.1 request.2 supplied (!FileImport.isPath dep.name)
    let site := some s!"{path}:{dep.line}"
    let (resolved,child) ← input.resolve choices request.2 site bundled
    let deps := resolved.dependencies.alter path.toString (fun edges => some (child.toString :: edges.getD []))
    input ← Snapshot.visit child {resolved with dependencies := deps} supplied choices {site}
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

/-- File commands and the editor share a capture, including explicit provider roots. -/
def loadEntry (path : System.FilePath) (supplied : Texts) (providers : List System.FilePath := []) : IO Files := do
  let snap ← Snapshot.capture [path] supplied {} {} providers
  IO.ofExcept snap.toFiles.bindFrameImports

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

end Vive.Source
