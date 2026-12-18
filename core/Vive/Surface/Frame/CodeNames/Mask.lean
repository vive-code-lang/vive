-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Codes
import Vive.Surface.Frame.Operands.Paths

namespace Vive.Surface.Frame.CodeMask

/-- Each selected bit comes from the lexical catalog. With no
    selector the mask includes every member. -/
def value (group : CodeGroup) (book : Token) : Option Token → Except String Nat
  | some key => group.value book.text key.text true
  | none => group.members.foldlM (fun acc (name,n) => do
      return acc ||| (← CodeGroup.bit book.text name n)) 0

/-- A selector's name belongs to the chosen family. Only its condition
    uses the enclosing value scope. -/
def member? (arg : Expr) : Option (Token × Option Expr) :=
  match namedArgument? arg with
  | some (key,test) => some (key,some test)
  | none => arg.bareName?.map (·,none)

/-- A conditional selector produces a word mask in both static and
    runtime calculations. -/
def conditional (op : Token) (args : List Expr) :=
  op.intrinsic "maskof" && args.any fun item => (namedArgument? item).isSome

end Vive.Surface.Frame.CodeMask
