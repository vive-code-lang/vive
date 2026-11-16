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
  depths : Std.HashMap String Nat := {}
  disk : Std.HashMap String String := {}
  bytes : Nat := 0
  deriving Inhabited

private structure Reader (m : Type → Type) where
  resolve : String → Site → String → m String
  read : String → Site → String → String → m Document
  standalone : Bool := false

private def readDocument (path : FilePath) (label : String) (atFile : String) (site : Site) : IO String := do
  let contents ← try Source.readRegularFile path 65537 catch err =>
    return ← IO.ofExcept (failAt atFile site "S_IMPORT" s!"cannot read module {label}: {err}")
  if contents.size > 65536 then
    return ← IO.ofExcept (failAt atFile site "S_LIMIT" "module source budget exceeded")
  let some text := String.fromUTF8? contents | IO.ofExcept (failAt atFile site "S_IMPORT" "module source must be UTF-8")
  return text

/-- A proposed file may not exist yet; resolve its existing ancestors to enforce the entry directory. -/
partial def overlayPath (path : FilePath) : IO FilePath := do
  if ← path.pathExists then return ← IO.FS.realPath path
  let some p := path.parent | return path
  let some n := path.fileName | return path
  if p == path then return path
  return (← overlayPath p) / n

private partial def visit [Monad m] [MonadExceptOf String m] (input : Reader m)
    (label fromFile : String) (site : Site) (expected : Option String)
    (depth : Nat) (s : ReadState) : m (ReadState × Nat) := do
  let bad := fun (code message : String) => throwThe String s!"{fromFile}:{site.line}:{site.column}: {code}: {message}"
  let actual ← input.resolve fromFile site label
  if s.active.contains actual then bad "S_IMPORT" "cyclic module imports are not supported"
  let s := {s with fileNames := s.fileNames.push (label,actual)}
  if let some i := s.byPath[actual]? then
    if expected.any (· != s.units[i]!.parsed.name.text) then bad "S_IMPORT" "import path and declared module name disagree"
    let height := s.depths.get! actual
    if height+depth > 16 then bad "S_LIMIT" "module graph depth budget exceeded"
    return (s,height)
  if depth > 16 || s.units.size >= 32 then bad "S_LIMIT" "module graph budget exceeded"
  let doc ← input.read fromFile site label actual
  let bytes := s.bytes+doc.text.utf8ByteSize
  if bytes > 256*1024 || doc.text.utf8ByteSize > 65536 then bad "S_LIMIT" "module source budget exceeded"
  let parsed ← match parseModule label doc.text with
    | .ok p => pure p
    | .error msg => throwThe String msg
  if input.standalone then
    if let some dep := parsed.imports[0]? then
      throwThe String s!"{label}:{dep.path.line}:{dep.path.column}: S_UNSUPPORTED: isolated checking requires a standalone source"
  let name := parsed.name.text
  if expected.any (· != name) then bad "S_IMPORT" "import path and declared module name disagree"
  if s.byName.contains name then bad "S_IMPORT" "one module identity cannot name two source files"
  let mut s := {s with bytes, units := s.units.push ⟨actual,label,doc.text,parsed⟩,
                       byPath := s.byPath.insert actual s.units.size, byName := s.byName.insert name,
                       active := s.active.insert actual, disk := doc.original.elim s.disk (s.disk.insert actual)}
  let mut qualifiers : Std.HashSet String := {}
  let mut height := 0
  for dep in parsed.imports do
    if qualifiers.contains dep.alias.text then
      throwThe String s!"{label}:{dep.alias.line}:{dep.alias.column}: S_IMPORT: duplicate import qualifier"
    qualifiers := qualifiers.insert dep.alias.text
    let child := ((FilePath.mk (dep.path.text.replace "." "/")).withExtension "vive").toString
    let (next,h) ← visit input child label dep.path.toSite (some dep.path.text) (depth+1) s
    s := next
    height := max height (h+1)
  return ({s with active := s.active.erase actual, depths := s.depths.insert actual height},height)

private def collect [Monad m] [MonadExceptOf String m] (reader : Reader m) (entry : String) : m ModuleGraph := do
  let (s,_) ← visit reader entry entry (Site.atPosition 1 1) none 0 {}
  return {root := s.units[0]!.parsed.name.text, modules := s.units, logicalFiles := s.fileNames,disk := s.disk}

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
        unless String.fromUTF8? (← Source.readRegularFile path 65537) == some original do return false
        seen := seen.insert path
    return true
  catch _ => return false

def single (file text : String) (parsed : ParsedModule) : ModuleGraph :=
  let label := (FilePath.mk file).fileName.getD file
  {root := parsed.name.text, modules := #[⟨file,label,text,parsed⟩], logicalFiles := #[(label,file)]}

end ModuleGraph
end Vive.Surface
