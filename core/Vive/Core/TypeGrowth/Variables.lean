-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.TypeTraversal

namespace Vive.Core.TypeGrowth

/-- Every variable below the root grows under at least one constructor. -/
def variables (t : Ty) (wrapped := false) : List (String × Bool) :=
  if let .var n := t then [(n, wrapped)]
  else t.collectTerms fun | .var n => some (n, true) | _ => none

def isGround (t : Ty) : Bool := !t.anyTerm (fun u => u matches .var _)

end Vive.Core.TypeGrowth
