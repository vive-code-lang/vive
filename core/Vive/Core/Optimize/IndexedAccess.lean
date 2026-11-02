-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Optimizer

inductive StorageKind where
  | words | bytes | host
  deriving BEq

/-- An index and width in the units of its checked storage descriptor. -/
structure Access where
  kind : StorageKind
  owner : Nat
  index : Arg
  width : Nat
  deriving BEq

def Access.ofOp : Op → Option Access
  | .host (.get _ s i) => some ⟨.host,s,i,1⟩
  | .load _ s i | .store s i _ => some ⟨.words,s,i,1⟩
  | .byteLoad _ s i layout | .octetLoad _ s i layout | .byteStore s i _ layout => some ⟨.bytes,s,i,layout.bytes⟩
  | _ => none

def Access.atInstr : Instr → Option Access
  | .step op .. => Access.ofOp op
  | _ => none

end Vive.Core.Optimizer
