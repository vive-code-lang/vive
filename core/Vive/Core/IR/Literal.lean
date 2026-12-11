-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core

/-- Program-owned immutable bytes, interned alongside the checked procedures. -/
structure ByteLiteral where
  data : Array UInt8
  region : Nat := 0
  /-- Native relocation. Reference resolves the symbol to its checked bytes
      before interning. An extent of zero is unresolved. -/
  linked : Option (String × Nat) := none
  deriving Repr, Inhabited

export IR (WordWidth)

/-- Immutable unsigned words supplied by a literal table declaration. -/
structure WordTable where
  width : WordWidth
  words : Array UInt64
  deriving Repr, Inhabited

end Vive.Core
