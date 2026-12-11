-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

namespace Vive.Core

/-- Share the operation printer across diagnostics without specializing every constructor. -/
@[nospecialize] def Operation.describe [Repr Slot] [Repr Word] (op : Operation Slot Word) : String :=
  reprStr op

end Vive.Core
