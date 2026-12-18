-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.OperandCases
import Vive.Core.IR.Word
import Vive.Memory.Syntax

namespace Vive.Core.IR

open scoped Vive.Operand in
with_operand_fields Bank
/-- Operations that observe an allocation bank or a scoped memory loan. -/
inductive BankOp (Slot Word : Type) where
  | save (bank : Nat) (value : Word)
  | restore (write.dst : Slot) (bank : Nat)
  | copy (update.dst : Slot) (offset : Word) (src : Slot) (start count : Word)
  | views (update.owner : Slot) (body : Memory.Program)
  | cleanup
  deriving Repr, Inhabited

abbrev Bank := BankOp Nat Arg

end Vive.Core.IR
