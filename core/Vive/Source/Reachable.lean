-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Indexed

namespace Vive.Source
namespace Reachable

abbrev Imports := Std.HashMap String (List String)
abbrev Paths := Std.HashSet String

def visit (deps : Imports) (seen : Paths) (roots : List String) : Paths :=
  Analysis.Reachable.visit deps seen roots

end Reachable

def reachableFiles (deps : Reachable.Imports) (file : String) : Reachable.Paths :=
  Reachable.visit deps {} [file]

structure ImportPaths where
  direct : Reachable.Paths
  reachable : Thunk Reachable.Paths

def ImportPaths.contains (imports : ImportPaths) (path : String) : Bool :=
  imports.direct.contains path || imports.reachable.get.contains path

def ImportPaths.erase (imports : ImportPaths) (path : String) : ImportPaths :=
  ⟨imports.direct.erase path, imports.reachable.map (·.erase path)⟩

/-- Local and direct names need no graph walk. All other queries in
    the same file share the transitive closure. -/
def importsFor (deps : Reachable.Imports) (file : String) : ImportPaths :=
  ⟨.ofList (file :: deps.getD file []), Thunk.mk fun _ => reachableFiles deps file⟩

end Vive.Source
