-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Instruction

namespace Vive.Core.IR

/-- A declaration and its procedure body. -/
structure Procedure (Decl Body : Type) where
  decl : Decl
  graph : Body
  deriving Repr, Inhabited

structure FieldIdentity where
  frame : String
  index : Nat
  owner : String
  deriving Repr, Inhabited, DecidableEq

end Vive.Core.IR
