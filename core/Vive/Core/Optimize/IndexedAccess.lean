-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Optimizer

inductive StorageKind where
  | words | bytes | octets | host
  deriving BEq, DecidableEq

def StorageKind.hasHeader : StorageKind → Bool
  | .words | .bytes => true
  | .octets | .host => false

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
  | .octetLoad _ s i layout => some ⟨.octets,s,i,layout.bytes⟩
  | .byteLoad _ s i layout | .byteStore s i _ layout => some ⟨.bytes,s,i,layout.bytes⟩
  | _ => none

def Access.atInstr : Instr → Option Access
  | .step op .. => Access.ofOp op
  | _ => none

end Vive.Core.Optimizer
