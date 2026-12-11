-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Emitter
import Vive.Runtime.Grants

namespace Vive.Compiler.Service

/-- The public entry and grants used by the wrapper, and the exact
workers selected for rendering. -/
structure Prepared where
  root : Core.CheckedProc
  grants : Runtime.Service.Grants
  lowering : Core.Native.Lowering

end Vive.Compiler.Service
