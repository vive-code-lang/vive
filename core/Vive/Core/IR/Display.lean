-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

namespace Vive.Core

/-- Share the operation printer across derived records and diagnostics.
    Keep the precedence requested by the surrounding representation. -/
@[noinline, nospecialize] def Operation.format [Repr Slot] [Repr Word] (op : Operation Slot Word)
    (prec : Nat) : Std.Format := reprPrec op prec

@[nospecialize] def Operation.describe [Repr Slot] [Repr Word] (op : Operation Slot Word) : String :=
  (op.format 0).pretty

end Vive.Core
