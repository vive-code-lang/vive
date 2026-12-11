-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Analysis.Membership

namespace Vive.Core.Proc

/-- Test names on one ordinary exit. The width counts candidate slots. -/
@[inline] def withExitMask (d : Proc) (ok : Bool) (width : Nat) (read : (String → Bool) → α) : α :=
  Analysis.withMembers width (if ok then d.yes else d.no) read

/-- A batch of slot queries shares the success and refusal masks. -/
@[inline] def withExitMasks (d : Proc) (width : Nat) (read : (String → Bool) → (String → Bool) → α) : α :=
  d.withExitMask true width fun yes => d.withExitMask false width (read yes)

end Vive.Core.Proc
