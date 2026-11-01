-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Program
import Vive.Compiler.ServiceC
import Vive.Values.Native
import Vive.Values.Reference.WordEntry
import Vive.Values.TableRows

namespace Vive.Compiler

def Program.executable (p : Program) (observe := false) : Frontend.Result C.TranslationUnit := do
  discard <| p.entry "main"
  if observe || p.serviceMain then
    return ← Service.executable (← p.reachable "main")
  Values.Reference.checkMain p.graph
  let entry ← Values.renderExport p.graph "main" "vive_values_main" [] .external
  return { entry.unit with
    declarations := entry.unit.declarations ++ ["#include <inttypes.h>", "#include <stdio.h>"],
    definitions := entry.unit.definitions ++ [C.function "int main(void)"
      ["  uint64_t result;", "  if (!vive_values_main(&result)) return 1;",
       "  printf(\"%\" PRIu64 \"\\n\", result);", "  return 0;"]] }

abbrev Exporter := String → String → C.Placement → Frontend.Result C.Export

/-- Specialize reachable procedures for each export. Exports from one checked
    region share its instance and table analysis without sharing host grants. -/
def Program.exporter (p : Program) (symbols trusted valueRoots : List String) : Frontend.Result Exporter := do
  Values.prepareExports p.graph trusted (symbols.length > 1) valueRoots

def Program.tableRows (p : Program) : Frontend.Result String := Values.tableRows p.graph

end Vive.Compiler
