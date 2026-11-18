-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word
import Vive.Memory.Syntax

namespace Vive.Core.IR

/-- Operations that observe an allocation bank or a scoped memory loan. -/
inductive BankOp (Slot Word : Type) where
  | save (bank : Nat) (value : Word)
  | restore (dst : Slot) (bank : Nat)
  | copy (dst : Slot) (offset : Word) (src : Slot) (start count : Word)
  | views (owner : Slot) (body : Memory.Program)
  | cleanup
  deriving Repr, Inhabited


abbrev Bank := BankOp Nat Arg

namespace Bank
export BankOp (save restore copy views cleanup)
end Bank

end Vive.Core.IR
