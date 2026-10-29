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

def trustedModulePaths : List String → IO (List String)
  | [] => pure []
  | "--trust-foreign-module" :: path :: rest => do
    let canonical ← IO.FS.realPath path
    return canonical.toString :: (← trustedModulePaths rest)
  | _ => throw <| IO.userError "expected --trust-foreign-module FILE after the export symbol"

/-- Share source checking across exports. Specialization and foreign admission
    still run separately for each requested entry. -/
def exporter (sources : SourceTexts) (flags : List String) (shareTables := false) : IO (String → String → Result String) := do
  let modules ← trustedModulePaths flags
  let emit ← IO.ofExcept <| parseForCheck sources >>= fun p => prepareSourceExports p modules shareTables
  return fun proc symbol => (emit proc symbol .external).map (·.code)

end Vive.Values.CLI
