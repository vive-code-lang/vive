-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Frame.Scalar
import Vive.Surface.Frame.TypePolicy

/-! The signature fixes result positions, defaults and ownership on each
    exit before the body is read. -/
namespace Vive.Surface.Frame

structure LogicalExits where
  qualifier : String := ""
  floatParam : Option String := none
  arithmetic : ArithmeticMode := .checked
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

def LogicalExits.canComplete (x : LogicalExits) (ok : Bool) (count : Nat) :=
  ok && !x.resultDefaults.isEmpty && count + x.resultDefaults.length == x.success.length

def LogicalExits.complete (x : LogicalExits) (ok : Bool) (es : List Expr) :=
  match es with
  | [] => []
  | e::_ => if x.canComplete ok es.length then es ++ x.resultDefaults.map (defaultLiteral e.site) else es

/-- Read the full constant row used to choose a match prefilter. -/
def literalResults? (exits? : Option LogicalExits) (c : Cursor) : Option (List Nat) := do
  let row ← terminalRow? c
  let some exits := exits? | return row
  unless exits.canComplete true row.length do return row
  guard (exits.resultDefaults.all (· >= 0))
  return row ++ exits.resultDefaults.map Int.toNat

end Vive.Surface.Frame
