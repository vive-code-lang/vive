-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Syntax.Scope

/-! A retained body carries its tokens and logical exit obligations. -/
namespace Vive.Surface.Frame

structure LogicalExits where
  masked : Bool := false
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

structure Body where
  tokens : Array Token
  logical : LogicalExits
  deriving Inhabited

end Vive.Surface.Frame
