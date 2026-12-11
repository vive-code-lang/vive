-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Parser

/-! Execute a complete generated C statement using the specified helpers. -/
namespace Vive.C.Scalar

def execText (text : String) (addr : Address) (store : Store) : Option Exit := do
  (← Parser.parseFragment text).exec addr store

end Vive.C.Scalar
