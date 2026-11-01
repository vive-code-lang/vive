import Vive.Frontend.ModelSource

namespace Vive

def Frontend.linkModules (modules : List Source.Module) : Frontend.Result Frontend.Document := do
  let docs ← modules.mapM Frontend.parseModule
  return { procs := (docs.flatMap (·.procs.toList)).toArray, frames := (docs.flatMap (·.frames.toList)).toArray }

/-- Read the resolved procedure and frame declarations in dependency order. -/
def readSource (path : System.FilePath) (sources : Source.Texts := []) : IO Frontend.Document := do
  let files ← Source.load path sources
  IO.ofExcept (files.modules >>= Frontend.linkModules)

end Vive
