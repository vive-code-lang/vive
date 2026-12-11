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

def LogicalExits.defaultsAfter (x : LogicalExits) (ok : Bool) (count : Nat) :=
  if ok && !x.resultDefaults.isEmpty then defaultSuffix (x.success.length - count) x.resultDefaults else []

def LogicalExits.canComplete (x : LogicalExits) (ok : Bool) (count : Nat) :=
  !(x.defaultsAfter ok count).isEmpty

def LogicalExits.complete (x : LogicalExits) (ok : Bool) (es : List Expr) :=
  match es with
  | [] => []
  | e::_ =>
    let defaults := x.defaultsAfter ok es.length
    if defaults.isEmpty then es else es ++ defaults.map (defaultLiteral e.site)

/-- Read the full constant row used to choose a match prefilter. -/
def literalResults? (exits? : Option LogicalExits) (c : Cursor) : Option (List Nat) := do
  let row ← terminalRow? c
  let some exits := exits? | return row
  let defaults := exits.defaultsAfter true row.length
  if defaults.isEmpty then return row
  guard (defaults.all (· >= 0))
  return row ++ defaults.map Int.toNat

end Vive.Surface.Frame
