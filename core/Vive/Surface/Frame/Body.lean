-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots.Names
import Vive.Source.Syntax
import Vive.Surface.Syntax.Scope

/-! A retained body carries its tokens, result roles and cleanup obligations. -/
namespace Vive.Surface.Frame

structure LogicalExits where
  qualifier : String := ""
  arithmetic : Source.ArithmeticMode := .checked
  success : List String
  resultDefaults : List Int := []
  failure : List String
  clearSuccess : List String
  clearFailure : List String
  readOnly : Std.HashSet String
  declaration : Source.Line
  openings : List PlaceBinding := []
  inputGroups : Source.InputGroups := {}
  headers : HeaderScope := {}
  deriving Inhabited

/-- A selection can name an immediate field when the header already
    opens its record for editing. Other field reads stay in their arm. -/
@[inline] def LogicalExits.choicePlace? (l : LogicalExits) (path : String → String)
    (owns : String → Bool) : Expr → Option Token
  | .name t => some t
  | .field (.name t) f =>
    let root := path t.text
    if l.openings.any (·.target.text == root) && !l.readOnly.contains root && owns root then
      some {t with text := t.text ++ "." ++ f.text}
    else none
  | _ => none

def LogicalExits.operandNames (e : LogicalExits) : LogicalExits :=
  {e with
    success := e.success.map SourceSlots.operandName, failure := e.failure.map SourceSlots.operandName
    clearSuccess := e.clearSuccess.map SourceSlots.operandName, clearFailure := e.clearFailure.map SourceSlots.operandName
    readOnly := SourceSlots.protectedNames.foldl (fun slots (n,key) =>
      if slots.contains n then slots.insert key else slots) e.readOnly}

structure Body where
  tokens : Array Token
  logical : LogicalExits
  deriving Inhabited

end Vive.Surface.Frame
