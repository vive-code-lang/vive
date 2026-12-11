-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

namespace Vive.Core

/-- Supply materialized table words to the optimizer and native emitter.
    The name identifies the concrete procedure in the requesting export. -/
abbrev TableReader := String → TableSpec → Result (Array UInt64)

end Vive.Core
