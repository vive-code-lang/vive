-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Scope
import Vive.SourceFiles
import Vive.LowLevel
import Vive.Values.Syntax

namespace Vive.Compiler

/-- Resolve the source declarations used by typed host interfaces. A host that
    supplies nominal storage metadata binds it before checking the typed graph.
    Partitioned procedures already have all the facts required for admission. -/
def storageDeclarations (input : Source.Files) :
    Frontend.Result (Option (Values.SourceDeclarations × Std.HashSet (String × String))) := do
  let mut storage := none
  for scope in ← scopes (← input.modules) do
    match scope.frame with
    | .partitioned => discard <| LowLevel.compileDocument (← Frontend.linkModules scope.modules)
    | .localSlots => storage := some (← Values.parseModuleDeclarations scope.modules, scope.instances)
  return storage

end Vive.Compiler
