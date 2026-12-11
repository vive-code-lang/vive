-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Numeric

/-! Operand types before evaluation, shared by calls and constructors. -/
namespace Vive.Surface.Frame

/-- A place has a declared type before evaluation. Other operands can
    supply their ordinary expression type if no place fixes the context. -/
structure OperandHints (m : Type → Type) (α : Type) where
  calls : Callables
  shapes : RecordShapes
  term : α → Expr
  declared : Expr → Option String
  ordinary : α → m String

def numericAtom (e : Expr) := integerAtom e || (decimalAtom? e).isSome

def OperandHints.literal (h : OperandHints m α) (value : α) := numericAtom (h.term value)

end Vive.Surface.Frame
