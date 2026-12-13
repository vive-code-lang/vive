-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Lexer
import Vive.Surface.Frame.TypeNames

/-! Place types shared by signature and body readers. -/
namespace Vive.Surface.Frame

export Source (ArithmeticMode)

def HeaderRoles.lookup (p : HeaderRoles) (name : String) := p.named[name]? <|> p.defaultType

namespace Logical

def typeWord (stop : List String) : Parse String := do
  let start ← get
  let raw ← typeOperand (parseWord stop)
  return TypeNames.expandNotation (← typeSpelling (boundWord start (← get).pos raw))

end Logical
end Vive.Surface.Frame
