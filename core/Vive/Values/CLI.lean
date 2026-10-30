import Vive.Values.CLI.Frontend
import Vive.Values.Native

namespace Vive.Values.CLI

private def standalone (p : Checked) : Result String := do
  checkMain p
  let code ← emitExport p "main" "vive_values_main"
  return code ++ "#include <inttypes.h>\n#include <stdio.h>\nint main(void) {\n" ++
    "  uint64_t result;\n  if (!vive_values_main(&result)) return 1;\n" ++
    "  printf(\"%\" PRIu64 \"\\n\", result);\n  return 0;\n}\n"

def native (sources : SourceTexts) : IO UInt32 := withCheckedProgram sources standalone

/-- Resolve the foreign grants and result conventions requested for this source group. -/
def exportOptions (symbols : List String) : List String → IO (List String × List String)
  | [] => pure ([], [])
  | "--trust-foreign-module" :: path :: rest => do
    let canonical ← IO.FS.realPath path
    let (trusted, values) ← exportOptions symbols rest
    return (canonical.toString :: trusted, values)
  | "--value-root" :: symbol :: rest => do
    unless symbols.contains symbol do throw <| IO.userError s!"unknown value export symbol '{symbol}'"
    let (trusted, values) ← exportOptions symbols rest
    return (trusted, symbol :: values)
  | _ => throw <| IO.userError "expected --trust-foreign-module FILE or --value-root C_SYMBOL after the export entries"

/-- Share source checking across exports. Specialization and foreign admission
    still run separately for each requested entry. -/
def exporter (sources : SourceTexts) (symbols flags : List String) : IO (String → String → Result RenderedExport) := do
  let (modules, valueRoots) ← exportOptions symbols flags
  let emit ← IO.ofExcept <| parseForCheck sources >>= fun p => prepareSourceExports p modules (symbols.length > 1) valueRoots
  return fun proc symbol => emit proc symbol .external

end Vive.Values.CLI
