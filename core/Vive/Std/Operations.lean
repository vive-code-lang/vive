-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Channel
import Vive.AtomicLibrary
import Vive.ProtocolLibrary
import Vive.Std.Manifest

namespace Vive.Std

/-- The checked operations supplied by Core's protocol libraries. -/
inductive ProtocolOp (Slot : Type) where
  | channel (op : Channel.Op)
  | sendWord (blocking : Bool) (slot : Slot)
  | recvWord (blocking : Bool) (slot : Slot)
  | publication (op : AtomicLibrary.Op)
  | transaction (op : ProtocolLibrary.Op)
  deriving Repr, Inhabited

abbrev Operation := ProtocolOp Nat

namespace Operation
export ProtocolOp (channel sendWord recvWord publication transaction)
end Operation

def ProtocolOp.library : Operation → Library
  | .channel _ | .sendWord .. | .recvWord .. => .channel
  | .publication _ => .publication
  | .transaction _ => .transaction

namespace Operation
export ProtocolOp (library)
end Operation

end Vive.Std
