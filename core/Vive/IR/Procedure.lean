-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IR.Instruction

namespace Vive.IR

/-- A procedure declaration and its resolved PC-indexed graph. Admission
    attaches the facts required by the declaration's calling convention. -/
structure Procedure (Decl Op Cut : Type) (frame : Frame) where
  decl : Decl
  code : Array (Instruction Op Cut frame)
  deriving Repr, Inhabited

end Vive.IR
