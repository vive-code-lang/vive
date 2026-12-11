-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Analysis.Membership
import Vive.Analysis.Indexed

namespace Vive.Core.Proc

/-- Test names on one ordinary exit. The width counts candidate slots. -/
@[inline] def withExitMask (d : Proc) (ok : Bool) (width : Nat) (read : (String → Bool) → α) : α :=
  Analysis.withMembers width (if ok then d.yes else d.no) read

/-- A batch of slot queries shares the success and refusal masks. -/
@[inline] def withExitMasks (d : Proc) (width : Nat) (read : (String → Bool) → (String → Bool) → α) : α :=
  d.withExitMask true width fun yes => d.withExitMask false width (read yes)

/-- Slots published on an exit, in argument order. -/
def exitSlots (d : Proc) (ok : Bool) : List Nat :=
  d.withExitMask ok d.args.length fun kept =>
    Analysis.Indexed.filterMap d.args fun i s => if kept s.name then some i else none

end Vive.Core.Proc
