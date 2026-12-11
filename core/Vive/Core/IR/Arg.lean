-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.IR.Arg

/-- Literals read no slot. For a register, check the one slot it reads. -/
@[inline] def onRegister (test : Nat → Bool) : Arg → Bool
  | .lit _ => true
  | .reg i => test i

end Vive.Core.IR.Arg
