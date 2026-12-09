-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Counters
import Vive.C.Scalar.Execution

/-! The two immutable operands of a native unsigned quotient and remainder. -/
namespace Vive.C.Scalar

def CType.wordWidth (narrow : Bool) : CType := if narrow then .u32 else .u64

namespace Divmod

def declarations (narrow : Bool) := [CType.wordWidth narrow, CType.wordWidth narrow]

def small (f : Fragment) := f.declarations == declarations true

def num := Expr.load (.temp 0)
def den := Expr.load (.temp 1)

end Divmod
end Vive.C.Scalar
