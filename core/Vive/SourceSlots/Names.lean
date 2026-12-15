-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Vive.Identifier.Qualified

/-! Source names shared by type declarations, procedure headers and frame slots. -/
namespace Vive.SourceSlots

abbrev Result := Except String

/-- A return without a label occupies a new typed slot. Its backtick
    keeps the name out of the namespace of authored symbols. -/
def anonymousResult := "#`result"

/-- A continuation or Boolean literal can share its label with a role.
    Keep the role's backticks in instructions and loan roots. -/
def protectedNames := [("else","`else`"),("true","`true`"),("false","`false`")]

def operandName (label : String) :=
  (protectedNames.lookup label).getD label

def protectedLabels := protectedNames.map Prod.swap

def operandLabel? (name : String) :=
  protectedLabels.lookup name

def operandLabel (name : String) :=
  (operandLabel? name).getD name

def identifier (name : String) : Result String :=
  if Identifier.valid name (allowHyphen := true) then .ok name
  else if name.isEmpty then .error "expected a name"
  else .error <|
    if Identifier.validPath name true then
      s!"unexpected qualified name '{name}'. Check the member and this file's imports. Declarations take plain names."
    else
      s!"invalid name '{name}'. Start with a letter or underscore, then use letters, digits, underscores or hyphens."

def operandRoot (name : String) :=
  Identifier.valid name true || (operandLabel? name).isSome

/-- File and package identities cannot be written as ordinary or
    backtick-quoted identifiers. -/
@[inline] def marked (s : String) := s.front == '#' && s.get ⟨1⟩ == '`'

@[inline] def spelling (name : String) :=
  if marked name then name.drop 2 else name

@[inline] def symbolEnd? (name : String) :=
  Identifier.prefixEnd? name true (if marked name then 2 else 0)

@[inline] def symbol (name : String) :=
  Identifier.valid name true (if marked name then 2 else 0)

def declaration (name : String) : Result String := do
  discard <| identifier (spelling name)
  return name

/-- A column worker belongs to one schema and one field. -/
def columnName (name : String) :=
  (Identifier.qualified name).any (fun s => symbol s.1 && Identifier.valid s.2)

/-- Typed storage marks an initially vacant slot with a question mark after its name. -/
def storageSlotName (spelling : String) : Result (String × Bool) := do
  let vacant := spelling.endsWith "?"
  return (← identifier (if vacant then spelling.dropRight 1 else spelling), vacant)

end Vive.SourceSlots
