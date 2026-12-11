-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Core

/-- Share an index across lookups. If Lean inlines the thunk constructor
    into a traversal, it can rebuild the index on every iteration. -/
@[noinline] def deferredIndex (build : Unit → α) : Thunk α :=
  Thunk.mk build

end Vive.Core
