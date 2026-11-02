-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Instruction

namespace Vive.Core.IR

/-- A procedure declaration and its resolved PC-indexed graph. Admission
    attaches the facts required by the checked operations. -/
structure Procedure (Decl Op : Type) where
  decl : Decl
  code : Array (Instruction Op)
  deriving Repr, Inhabited

structure FieldIdentity where
  frame : String
  index : Nat
  owner : String
  deriving Repr, Inhabited, DecidableEq

end Vive.Core.IR
