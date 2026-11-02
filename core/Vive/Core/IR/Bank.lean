-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word
import Vive.Memory

namespace Vive.Core.IR

/-- Operations that observe an allocation bank or a scoped memory loan. -/
inductive Bank where
  | save (bank : Nat) (value : Arg)
  | restore (dst bank : Nat)
  | copy (dst : Nat) (offset : Arg) (src : Nat) (start count : Arg)
  | views (owner : Nat) (body : Memory.Program)
  | cleanup
  deriving Repr, Inhabited

end Vive.Core.IR
