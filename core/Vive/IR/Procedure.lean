-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IR.Instruction

namespace Vive.IR

/-- A procedure declaration and its resolved PC-indexed graph. Admission
    attaches the facts required by the checked operations. -/
structure Procedure (Decl Op Cut : Type) (control : Control) where
  decl : Decl
  code : Array (Instruction Op Cut control)
  deriving Repr, Inhabited

end Vive.IR
