-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.Operands.Paths

namespace Vive.Surface.Frame.CodeMask

/-- Without selectors the mask contains every assigned bit. -/
def whole (group : CodeGroup) (family : String) : Except String Nat :=
  group.members.foldlM (fun bits (name,n) => do return bits ||| (← CodeGroup.bit family name n)) 0

/-- A selector's name belongs to the chosen family. Only its condition
    uses the enclosing value scope. -/
def member? (arg : Expr) : Option (Token × Option Expr) :=
  match namedArgument? arg with
  | some (key,test) => some (key,some test)
  | none => arg.bareName?.map (·,none)

end Vive.Surface.Frame.CodeMask
