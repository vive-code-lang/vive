-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations
import ViveSourceIO
import Lean.Data.Json.FromToJson

namespace Vive.Surface
open _root_.System

/-- A document has a physical origin for linking and a root-relative label for diagnostics. -/
structure UnitSource where
  path : String
  label : String
  source : String
  parsed : ParsedModule
  deriving Inhabited

/-- A saved logical-to-physical mapping keeps symbolic links reproducible after the source tree moves. -/
structure ModuleCapture where
  entry : String
  logicalFiles : Array (String × String)
  deriving Inhabited, Lean.FromJson, Lean.ToJson

structure ModuleGraph where
  root : String
  modules : Array UnitSource
  logicalFiles : Array (String × String)
  /-- Physical files actually read, independent of any proposed text overlay. -/
  disk : Std.HashMap String String := {}
  requested : Option FilePath := none
  /-- Rich units retain their unlowered bodies until lexical names are bound. -/
  frames : Std.HashMap String Frame.Pending := {}
  deriving Inhabited

namespace ModuleGraph

private structure Document where
  text : String
  original : Option String := none
  deriving Inhabited

private structure ReadState where
  units : Array UnitSource := #[]
  fileNames : Array (String × String) := #[]
  byPath : Std.HashMap String Nat := {}
  byName : Std.HashSet String := {}
  active : Std.HashSet String := {}
  disk : Std.HashMap String String := {}
  deriving Inhabited

private structure Reader (m : Type → Type) where
  resolve : String → Site → String → m String
  read : String → Site → String → String → m Document
  standalone : Bool := false

private def readDocument (path : FilePath) (label : String) (atFile : String) (site : Site) : IO String := do
  let contents ← try Source.readRegularFile path catch err =>
    return ← IO.ofExcept (failAt atFile site "S_IMPORT" s!"cannot read module {label}: {err}")
  let some text := String.fromUTF8? contents | IO.ofExcept (failAt atFile site "S_IMPORT" "module source must be UTF-8")
  return text

/-- A proposed file may not exist yet; resolve its existing ancestors to enforce the entry directory. -/
partial def overlayPath (path : FilePath) : IO FilePath := do
  if ← path.pathExists then return ← IO.FS.realPath path
  let some p := path.parent | return path
  let some n := path.fileName | return path
  if p == path then return path
  return (← overlayPath p) / n

/-- Project files and overlays take precedence over the compiler's library. -/
def bundledFile (label : String) : IO (Option FilePath) := do
  unless label.startsWith "std/" do return none
  let path := (← IO.appPath).parent.getD "." / "../../.." / label
  if ← path.pathExists then return some (← IO.FS.realPath path)
  return none

private inductive Step where
  | openFile (label fromFile : String) (site : Site) (expected : Option String)
  | closeFile (path : String)
  deriving Inhabited

/-- Walk the requested closure once in lexical order. Active paths distinguish
    cycles from sharing. Every logical spelling is saved for stale-file checks. -/
private partial def collect [Monad m] [MonadExceptOf String m] (input : Reader m) (entry : String) : m ModuleGraph := do
  let mut s : ReadState := {}
  let mut frames := {}
  let mut pending := [Step.openFile entry entry (Site.atPosition 1 1) none]
  while !pending.isEmpty do
    let step := pending.head!
    pending := pending.tail!
    match step with
    | .closeFile path => s := {s with active := s.active.erase path}
    | .openFile label fromFile site expected =>
      let bad := fun (message : String) => throwThe String s!"{fromFile}:{site.line}:{site.column}: S_IMPORT: {message}"
      let actual ← input.resolve fromFile site label
      if s.active.contains actual then bad "cyclic module imports are not supported"
      s := {s with fileNames := s.fileNames.push (label,actual)}
      if let some i := s.byPath[actual]? then
        if expected.any (· != s.units[i]!.parsed.name.text) then bad "import path and declared module name disagree"
        continue
      let doc ← input.read fromFile site label actual
      let (parsed,frame) ← match readGraphUnit label doc.text actual with
        | .ok unit => pure unit
        | .error msg => throwThe String msg
      if let some p := frame then frames := frames.insert parsed.name.text p
      if input.standalone then
        if let some dep := parsed.imports[0]? then
          throwThe String s!"{label}:{dep.path.line}:{dep.path.column}: S_UNSUPPORTED: isolated checking requires a standalone source"
      let name := parsed.name.text
      if expected.any (· != name) then bad "import path and declared module name disagree"
      if s.byName.contains name then bad "one module identity cannot name two source files"
      s := {s with units := s.units.push ⟨actual,label,doc.text,parsed⟩,
                   byPath := s.byPath.insert actual s.units.size, byName := s.byName.insert name,
                   active := s.active.insert actual, disk := doc.original.elim s.disk (s.disk.insert actual)}
      let mut qualifiers : Std.HashSet String := {}
      let mut children := []
      -- A provider without value declarations binds its imports in the place loader.
      let imports := if parsed.declarations.isEmpty && frames.contains name then #[] else parsed.imports
      for dep in imports do
        if qualifiers.contains dep.alias.text then
          throwThe String s!"{label}:{dep.alias.line}:{dep.alias.column}: S_IMPORT: duplicate import qualifier"
        qualifiers := qualifiers.insert dep.alias.text
        let child := ((FilePath.mk (dep.path.text.replace "." "/")).withExtension "vive").toString
        children := Step.openFile child label dep.path.toSite (some dep.path.text) :: children
      pending := children.reverse ++ Step.closeFile actual :: pending
  return {root := s.units[0]!.parsed.name.text, modules := s.units, logicalFiles := s.fileNames,disk := s.disk, frames}

/-- Load and parse a lexical import closure. An editor or another source loader may supply
    a complete file overlay; those inputs belong to that caller rather than the filesystem. -/
def load (path : FilePath) (source : Option String := none) (files : Std.HashMap String String := {})
    (standalone := false) (entryRead : Option String := none) : IO ModuleGraph := do
  let requested := (← IO.currentDir) / path
  let entry ← overlayPath requested
  let root := entry.parent.getD "."
  let entryLabel := entry.fileName.getD entry.toString
  let resolve := fun atFile (site : Site) label => do
    let logical := root / label
    let actual ← overlayPath logical
    if label.startsWith "std/" && !files.contains label && !files.contains actual.toString &&
        !(← logical.pathExists) then
      if let some std ← bundledFile label then return std.toString
    unless root.components.isPrefixOf actual.components do
      throwThe String s!"{atFile}:{site.line}:{site.column}: S_IMPORT: module path escapes the entry directory"
    return actual.toString
  let read := fun atFile site label actual => do
    let supplied := files[label]? <|> files[(root / label).toString]? <|> files[actual]?
    let replacement := if label == entryLabel then source else none
    if let some text := supplied then return ⟨replacement.getD text,none⟩
    if let some text := replacement then
      if !(← (FilePath.mk actual).pathExists) then return ⟨text,none⟩
    let original ← match entryRead with
      | some text => if label == entryLabel then pure text else readDocument actual label atFile site
      | none => readDocument actual label atFile site
    return ⟨replacement.getD original,some original⟩
  let graph ← IO.ofExcept (← (collect (m := ExceptT String IO) ⟨resolve,read,standalone⟩ entryLabel).run)
  return {graph with requested}

def capture (g : ModuleGraph) : ModuleCapture := ⟨g.modules[0]!.label,g.logicalFiles⟩

/-- Replay the same graph and admission rules using the canonical inputs captured on the host. -/
def restore (c : ModuleCapture) (documents : Std.HashMap String String) : Except String ModuleGraph := do
  let labels := Std.HashMap.ofList c.logicalFiles.toList
  let resolve := fun atFile site label => do
    let some physical := labels[label]? | failAt atFile site "S_IMPORT" s!"missing captured logical file {label}"
    return physical
  let read := fun atFile site label actual => do
    let some source := documents[actual]? | failAt atFile site "S_IMPORT" s!"missing captured source for {label}"
    return ⟨source,none⟩
  collect ⟨resolve,read,false⟩ c.entry

/-- Recheck bytes and link destinations for the disk-backed portion of the capture. -/
def unchanged (g : ModuleGraph) : IO Bool := do
  if g.disk.isEmpty then return true
  let rootFile := g.modules[0]!
  let dir := (FilePath.mk rootFile.path).parent.getD "."
  try
    let mut seen : Std.HashSet String := {}
    for (label,path) in g.logicalFiles do
      let some original := g.disk[path]? | continue
      let logical := if label == rootFile.label then g.requested.getD (dir/label) else dir/label
      unless (← IO.FS.realPath logical).toString == path do return false
      unless seen.contains path do
        unless String.fromUTF8? (← Source.readRegularFile path) == some original do return false
        seen := seen.insert path
    return true
  catch _ => return false

def single (file text : String) (parsed : ParsedModule) : ModuleGraph :=
  let label := (FilePath.mk file).fileName.getD file
  {root := parsed.name.text, modules := #[⟨file,label,text,parsed⟩], logicalFiles := #[(label,file)]}

end ModuleGraph
end Vive.Surface
