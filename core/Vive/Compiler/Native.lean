-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.ServiceC
import Vive.Core.Native
import Vive.Core.Reference.WordEntry
import Vive.Core.TableRows

namespace Vive.Compiler

def _root_.Vive.Core.Checked.executable (p : Core.Checked) (observe := false) : Frontend.Result C.TranslationUnit := do
  discard <| p.entry "main"
  if observe || p.serviceMain then
    return ← Service.executable (← p.reachable "main")
  Core.Reference.checkMain p
  let entry ← Core.renderExport p "main" "vive_core_main" [] .external
  return { entry.unit with
    declarations := entry.unit.declarations ++ ["#include <inttypes.h>", "#include <stdio.h>"],
    definitions := entry.unit.definitions ++ [C.function "int main(void)"
      ["  uint64_t result;", "  if (!vive_core_main(&result)) return 1;",
       "  printf(\"%\" PRIu64 \"\\n\", result);", "  return 0;"]] }

abbrev Exporter := String → String → C.Placement → Frontend.Result C.Export

/-- Specialize reachable procedures for each export. Exports from one checked
    region share its instance and table analysis without sharing host grants. -/
def _root_.Vive.Core.Checked.exporter (p : Core.Checked) (symbols trusted valueRoots : List String) : Frontend.Result Exporter := do
  Core.prepareExports p trusted (symbols.length > 1) valueRoots

def _root_.Vive.Core.Checked.tableRows (p : Core.Checked) : Frontend.Result String := Core.tableRows p

end Vive.Compiler
