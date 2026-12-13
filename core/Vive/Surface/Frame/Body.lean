-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Syntax.Scope
import Vive.Surface.Frame.Codes.Data

/-! A retained body carries its code selections and logical exit obligations. -/
namespace Vive.Surface.Frame

structure LogicalExits where
  masked : Bool := false
  qualifier : String := ""
  floatParam : Option String := none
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

structure Logical.ScopedBody where
  tokens : Array Token
  members : CodeSymbols := .none
  deriving Inhabited

structure Body extends Logical.ScopedBody where
  logical : LogicalExits
  deriving Inhabited

end Vive.Surface.Frame
