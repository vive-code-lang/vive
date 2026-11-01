import Std

namespace Vive.Compiler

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

end Vive.Compiler
