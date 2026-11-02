-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Channel
import Vive.AtomicLibrary
import Vive.ProtocolLibrary
import Vive.Std.Manifest

namespace Vive.Std

/-- The checked operations supplied by Core's protocol libraries. -/
inductive Operation where
  | channel (op : Channel.Op)
  | sendWord (blocking : Bool) (slot : Nat)
  | recvWord (blocking : Bool) (slot : Nat)
  | publication (op : AtomicLibrary.Op)
  | transaction (op : ProtocolLibrary.Op)
  deriving Repr, Inhabited

def Operation.library : Operation → Library
  | .channel _ | .sendWord .. | .recvWord .. => .channel
  | .publication _ => .publication
  | .transaction _ => .transaction

end Vive.Std
