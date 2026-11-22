-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.LoopProfile
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Compiler.ServiceC
import Vive.Core.Native
import Vive.Core.Reference.WordEntry

namespace Vive.Compiler

def executable (p : Core.Checked) (observe := false) (policy : Core.Loops.PolicyFile := {}) (trusted : List String := []) (options : Core.Optimizer.Options := {}) : Frontend.Result C.TranslationUnit := do
  discard <| p.entry "main"
  if observe || Service.selected p then
    return ← Service.executable (← p.reachable "main") trusted options
  Core.Reference.checkMain p
  let entry ← Core.renderExport p "main" "vive_core_main" trusted .external policy options
  return { entry.unit with
    declarations := entry.unit.declarations ++ ["#include <inttypes.h>", "#include <stdio.h>"],
    definitions := entry.unit.definitions ++ [C.function "int main(void)"
      ["  uint64_t result;", "  if (!vive_core_main(&result)) return 1;",
       "  printf(\"%\" PRIu64 \"\\n\", result);", "  return 0;"]] }

abbrev Exporter := String → String → C.Placement → Frontend.Result C.Export

/-- Specialize reachable procedures for each export. Exports from one checked
    region share its instance and table analysis without sharing host grants. -/
def exporter (p : Core.Checked) (symbols trusted valueRoots : List String)
    (policy : Core.Loops.PolicyFile := {}) (options : Core.Optimizer.Options := {}) (workspaceRoots : List String := []) (binding : Option Core.Native.BorrowedABI.Request := none)
    (cBinding : Option HostView.C.Binding := none) (withInterface := false) : Frontend.Result Exporter := do
  Core.prepareExports p trusted (symbols.length > 1) valueRoots policy options workspaceRoots binding cBinding withInterface


end Vive.Compiler
