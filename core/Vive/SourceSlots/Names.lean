-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

/-! Source names shared by type declarations, procedure headers and frame slots. -/
namespace Vive.SourceSlots

abbrev Result := Except String

def identifier (name : String) : Result String :=
  if Identifier.valid name (allowHyphen := true) then .ok name
  else if name.isEmpty then .error "expected a name"
  else .error s!"invalid name '{name}'; a name must start with a letter or underscore"

/-- Typed storage marks an initially vacant slot with a question mark after its name. -/
def storageSlotName (spelling : String) : Result (String × Bool) := do
  let vacant := spelling.endsWith "?"
  return (← identifier (if vacant then spelling.dropRight 1 else spelling), vacant)

end Vive.SourceSlots
