-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

namespace Vive.Core.Declarations

/-- Occupancy on an ordinary exit is conditional on taking that exit. -/
structure Formal where
  name : String
  ty : Ty
  entry : Bool
  ok : Bool
  err : Bool
  loanFrom : Option String
  loanFromAny? : Option (List String) := none
  pairedFrom? : Option (String × String) := none
  valueInput? : Option Bool := none
  deriving Repr

end Vive.Core.Declarations
