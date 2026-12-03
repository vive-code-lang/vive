-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations
import Vive.Analysis.ResultOrder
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

namespace Traversal

inductive Step where
  | openFile (label fromFile : String) (site : Site) (expected : Option String)
  | closeFile (path : String)
  deriving Inhabited

structure Document where
  text : String
  original : Option String := none
  deriving Inhabited

structure ReadState where
  pending : List Step := []
  frames : Std.HashMap String Frame.Pending := {}
  units : Array UnitSource := #[]
  fileNames : Array (String × String) := #[]
  byPath : Std.HashMap String Nat := {}
  byName : Std.HashSet String := {}
  active : Std.HashSet String := {}
  disk : Std.HashMap String String := {}
  deriving Inhabited

structure Reader (m : Type → Type) where
  resolve : String → Site → String → m String
  read : String → Site → String → String → m Document
  standalone : Bool := false

def initial (entry : String) : ReadState :=
  {pending := [.openFile entry entry (Site.atPosition 1 1) none]}

def ReadState.graph (s : ReadState) : ModuleGraph :=
  {root := s.units[0]!.parsed.name.text, modules := s.units, logicalFiles := s.fileNames, disk := s.disk, frames := s.frames}

def refError (fromFile : String) (site : Site) (message : String) :=
  s!"{fromFile}:{site.line}:{site.column}: S_IMPORT: {message}"

def importLabel (dep : ImportDecl) :=
  ((FilePath.mk (dep.path.text.replace "." "/")).withExtension "vive").toString

def child (label : String) (dep : ImportDecl) : Step :=
  .openFile (importLabel dep) label dep.path.toSite (some dep.path.text)

def children (label : String) (imports : Array ImportDecl) : Except String (List Step) := do
  let mut qualifiers : Std.HashSet String := {}
  let mut opens := []
  for dep in imports do
    if qualifiers.contains dep.alias.text then
      throw (refError label dep.alias.toSite "duplicate import qualifier")
    qualifiers := qualifiers.insert dep.alias.text
    opens := child label dep :: opens
  return opens.reverse

def ReadState.track (s : ReadState) (label actual : String) (pending : List Step) : ReadState :=
  {s with pending, fileNames := s.fileNames.push (label,actual)}

def ReadState.complete (s : ReadState) (path : String) (pending : List Step) : ReadState :=
  {s with pending, active := s.active.erase path}

def ReadState.publish (s : ReadState) (unit : UnitSource) (frame : Option Frame.Pending)
    (original : Option String) (opens : List Step) : ReadState :=
  let name := unit.parsed.name.text
  {s with units := s.units.push unit, frames := frame.elim s.frames (s.frames.insert name),
          byPath := s.byPath.insert unit.path s.units.size, byName := s.byName.insert name,
          active := s.active.insert unit.path, disk := original.elim s.disk (s.disk.insert unit.path),
          pending := opens ++ Step.closeFile unit.path :: s.pending}

/-- A provider without value declarations binds its imports in the place loader. -/
def dependencies (parsed : ParsedModule) (hasFrame : Bool) : Array ImportDecl :=
  if parsed.declarations.isEmpty && hasFrame then #[] else parsed.imports

def readUnit (s : ReadState) (standalone : Bool) (label actual fromFile : String) (site : Site)
    (expected : Option String) (doc : Document) : Except String ReadState := do
  let (parsed,frame) ← readGraphUnit label doc.text actual
  if standalone then
    if let some dep := parsed.imports[0]? then
      throw s!"{label}:{dep.path.line}:{dep.path.column}: S_UNSUPPORTED: isolated checking requires a standalone source"
  let name := parsed.name.text
  if expected.any (· != name) then throw (refError fromFile site "import path and declared module name disagree")
  if s.byName.contains name then throw (refError fromFile site "one module identity cannot name two source files")
  let opens ← children label (dependencies parsed frame.isSome)
  return s.publish ⟨actual,label,doc.text,parsed⟩ frame doc.original opens

/-- Advance the depth-first traversal by one file open or close.
    An active path identifies a cycle. A completed path can be shared. -/
def advance [Monad m] [MonadExceptOf String m] (input : Reader m) (s : ReadState) : m (ForInStep ReadState) := do
  match s.pending with
  | [] => return .done s
  | .closeFile path :: pending => return .yield (s.complete path pending)
  | .openFile label fromFile site expected :: pending =>
    let actual ← input.resolve fromFile site label
    if s.active.contains actual then throwThe String (refError fromFile site "cyclic module imports are not supported")
    let next := s.track label actual pending
    if let some i := s.byPath[actual]? then
      if expected.any (· != s.units[i]!.parsed.name.text) then
        throwThe String (refError fromFile site "import path and declared module name disagree")
      return .yield next
    let doc ← input.read fromFile site label actual
    match readUnit next input.standalone label actual fromFile site expected doc with
    | .ok unit => return .yield unit
    | .error msg => throwThe String msg

/-- Walk the requested closure once in lexical order. Every logical
    spelling is saved for stale-file checks. -/
def collect [Monad m] [MonadExceptOf String m] [ForIn m Lean.Loop Unit] (input : Reader m) (entry : String) : m ModuleGraph := do
  let state ← forIn Lean.Loop.mk (initial entry) fun _ s => advance input s
  return state.graph

open scoped Vive.Analysis.ResultOrder

@[specialize] def loop (next : β → Except String (ForInStep β)) (s : β) : Except String β := do
  match ← next s with
  | .done x => return x
  | .yield x => loop next x
partial_fixpoint

scoped instance : ForIn (Except String) Lean.Loop Unit where
  forIn _ b f := loop (f ()) b

def captured (c : ModuleCapture) (documents : Std.HashMap String String) : Reader (Except String) :=
  let labels := Std.HashMap.ofList c.logicalFiles.toList
  let resolve := fun atFile site label => do
    let some physical := labels[label]? | failAt atFile site "S_IMPORT" s!"missing captured logical file {label}"
    return physical
  let read := fun atFile site label actual => do
    let some source := documents[actual]? | failAt atFile site "S_IMPORT" s!"missing captured source for {label}"
    return ⟨source,none⟩
  ⟨resolve,read,false⟩

end Traversal

end ModuleGraph
end Vive.Surface
