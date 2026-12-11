-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

namespace Vive.Surface.Intrinsic

/-- The full interval of a built-in integer. The caller chooses its nominal identity. -/
def integer? (name : String) : Option Core.IntDomain :=
  if name == "word" then some .word else (Core.IntRep.ofName? name).map .full

end Vive.Surface.Intrinsic
