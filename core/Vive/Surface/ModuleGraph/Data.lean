-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.ModuleGraph.Capture
import Vive.Surface.Frame.Pending
import Vive.Surface.Syntax.Declarations

namespace Vive.Surface
open _root_.System

/-- A document has a physical origin for linking and a root-relative label for diagnostics. -/
structure UnitSource where
  path : String
  label : String
  source : String
  parsed : ParsedModule
  deriving Inhabited

structure ModuleGraph where
  root : String
  modules : Array UnitSource
  logicalFiles : Array (String × String)
  /-- Physical files actually read, independent of any proposed text overlay. -/
  disk : Std.HashMap String String := {}
  requested : Option FilePath := none
  /-- Rich units retain their unlowered bodies until lexical names are bound. -/
  frames : Std.HashMap String Frame.Pending := {}
  /-- Library spellings that redirected a lexical import to its physical source. -/
  libraryAliases : Array (String × String) := #[]
  deriving Inhabited

namespace ModuleGraph

/-- Keep higher-priority missing candidates and a selected symbolic link with their target. -/
structure ResolvedFile where
  path : String
  redirects : List String := []

def ResolvedFile.record (r : ResolvedFile) (aliases : Array (String × String)) (selected := r.path) :=
  r.redirects.foldl (fun acc name => acc.push (name,selected)) aliases

def hasValueFunctions (graph : ModuleGraph) : Bool :=
  graph.modules[0]!.parsed.declarations.any (·.value matches .function .. | .projection ..)

/-- A namespace that reaches place declarations still owns its lexical
    types. Only a place unit without value functions uses the frame alone. -/
def checksValues (graph : ModuleGraph) : Bool :=
  !graph.frames.contains graph.root || graph.hasValueFunctions

def pathsByLabel (g : ModuleGraph) : Std.HashMap String String :=
  Analysis.toMapArray g.modules fun m => (m.label,m.path)

def capture (g : ModuleGraph) : ModuleCapture := ⟨g.modules[0]!.label,g.logicalFiles⟩

def single (file text : String) (parsed : ParsedModule) : ModuleGraph :=
  let label := (FilePath.mk file).fileName.getD file
  {root := parsed.name.text, modules := #[⟨file,label,text,parsed⟩], logicalFiles := #[(label,file)]}

end ModuleGraph
end Vive.Surface
