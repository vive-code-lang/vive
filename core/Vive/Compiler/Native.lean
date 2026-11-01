-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Program
import Vive.Native
import Vive.Values.Native
import Vive.Values.Reference.WordEntry
import Vive.Values.TableRows

namespace Vive.Compiler

def Program.executable (p : Program) : Frontend.Result C.TranslationUnit := do
  match ← p.entry "main" with
  | .partitioned graph => Vive.Native.lowerExecutable graph (← LowLevel.checkExecutable graph)
  | .localSlots graph =>
    Values.Reference.checkMain graph
    let entry ← Values.renderExport graph "main" "vive_values_main" [] .external
    return { entry.unit with
      declarations := entry.unit.declarations ++ ["#include <inttypes.h>", "#include <stdio.h>"],
      definitions := entry.unit.definitions ++ [C.function "int main(void)"
        ["  uint64_t result;", "  if (!vive_values_main(&result)) return 1;",
         "  printf(\"%\" PRIu64 \"\\n\", result);", "  return 0;"]] }

abbrev Exporter := String → String → C.Placement → Frontend.Result C.Export

private def lowerFrame (graph : LowLevel.Checked) (valueRoots : List String) : Exporter :=
  fun name symbol placement => do
  if valueRoots.contains symbol then
    throw "foreign module grants and by-value roots require a typed host entry"
  if let .embedded _ := placement then throw "local embedding requires a typed host entry"
  let translation ← Vive.Native.lowerExport graph (← BufferExport.check graph name) symbol
  return {symbol, unit := translation, providers := [], fpEnvironment := false}

/-- Specialize reachable procedures for each export. Exports from one checked
    region share its instance and table analysis without sharing host grants. -/
def Program.exporter (p : Program) (symbols trusted valueRoots : List String) : Frontend.Result Exporter := do
  if !trusted.isEmpty && p.sections.toList.all (fun u => match u with | .partitioned _ => true | _ => false) then
    throw "foreign module grants require a typed host entry"
  let lower (unit : Admission) : Frontend.Result Exporter := match unit with
    | .partitioned graph => pure (lowerFrame graph valueRoots)
    | .localSlots graph => Values.prepareExports graph trusted (symbols.length > 1) valueRoots
  let roots ← p.sections.mapM lower
  return fun name symbol placement => do
    roots[← p.lookup name] name symbol placement

def Program.tableRows (p : Program) : Frontend.Result String := do
  let rows ← p.sections.toList.mapM fun
    | .partitioned _ => pure ""
    | .localSlots graph => Values.tableRows graph
  return "\n".intercalate (rows.filter (!·.isEmpty))

end Vive.Compiler
