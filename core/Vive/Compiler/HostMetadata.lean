-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.HostOwned
import Vive.Source.Module.Files

namespace Vive.Compiler

/-- The grant names an opaque declaration at its origin, independently of
    the names a caller selects. Core checks the exact origin and geometry. -/
def bindHostMetadata (files : Source.Files) (source : String) (p : Core.Program) : Core.Result Core.Program :=
  Core.HostOwned.bindMetadata source p fun origin name =>
    (files.names.getD origin {}).own.nominals.getD name name

end Vive.Compiler
