import Vive.SourceSlots.Names
import Vive.System.SlotKind

/-! Read and print the occupancy of library frame slots. -/
namespace Vive.SourceSlots

structure Field where
  name : String
  kind : System.Kind
  deriving Repr

private def kind : String → Result System.Kind
  | "vacant" => .ok .vacant
  | "word" => .ok .word
  | "owner" => .ok .owner
  | other => .error s!"unknown slot type '{other}'"

def parse (token : String) : Result Field := do
  match token.splitOn ":" with
  | [name] => return ⟨← identifier name, .vacant⟩
  | [name, tag] => return ⟨← identifier name, ← kind tag⟩
  | _ => throw s!"expected a name or 'name:type', found '{token}'"

def Field.token (f : Field) : String :=
  match f.kind with
  | .vacant => f.name
  | .word => f.name ++ ":word"
  | .owner => f.name ++ ":owner"

end Vive.SourceSlots
