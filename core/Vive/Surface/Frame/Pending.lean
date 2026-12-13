-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Syntax.Scope
import Vive.Surface.Frame.Codes.Data

/-! A pending module retains the located tokens, code selections and
    exit obligations needed to lower each body after import binding. -/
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
  logical : Option LogicalExits := none
  deriving Inhabited

structure Entry where
  declaration : Source.Declaration
  body : Option Body := none

/-- Keep located procedure tokens until the loader has bound the file's imports.
    Package admission may remove logical import declarations, so identify each
    body by its declaration site. -/
structure Pending where
  unit : Source.Module
  ordinary : Bool := false
  sourceModule : Option String := none
  bodies : Std.HashMap (Nat × Nat) Body := {}
  deriving Inhabited

/-- The unit can contain lowered value declarations from other files.
    A deferred body belongs to a position in this file alone. -/
def Pending.body? (p : Pending) (d : Source.Declaration) : Option Body :=
  if d.header.file == p.unit.file then p.bodies[(d.header.number,d.header.column)]? else none

def Pending.add (p : Pending) (d : Source.Declaration) (body : Option Body := none) : Pending :=
  let bodies := body.elim p.bodies fun b => p.bodies.insert (d.header.number,d.header.column) b
  {p with unit := {p.unit with declarations := p.unit.declarations.push d}, bodies}

def Pending.addEntries (p : Pending) (xs : List Entry) : Pending :=
  xs.foldl (fun a x => a.add x.declaration x.body) p

end Vive.Surface.Frame
