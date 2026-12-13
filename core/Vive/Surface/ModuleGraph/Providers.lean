-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.ModuleGraph

namespace Vive.Surface.ModuleGraph

/-- Resolve an explicit provider selection at the command or source directory. -/
def providerPaths (paths : List System.FilePath) (buffers : Std.HashMap String String := {})
    (directory : Option System.FilePath := none) : IO (List System.FilePath) := do
  if paths.isEmpty then return []
  let dir ← directory.elim IO.currentDir pure
  paths.mapM fun file => do return dir / (← entryPath file buffers dir)

end Vive.Surface.ModuleGraph
