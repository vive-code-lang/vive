import Vive.System.SlotKind

/-! Physical slots have the same spelling in a procedure and a library frame. -/
namespace Vive.SourceSlots

abbrev Result := Except String

structure Field where
  name : String
  kind : System.Kind
  deriving Repr

def identifier (name : String) : Result String := do
  let first :: rest := name.toList | throw "expected a name"
  unless (first.isAlpha || first == '_') &&
      rest.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throw s!"invalid name '{name}'; a name must start with a letter or underscore"
  return name

/-- Typed storage marks an initially vacant slot with a question mark after its name. -/
def storageSlotName (spelling : String) : Result (String × Bool) := do
  let vacant := spelling.endsWith "?"
  return (← identifier (if vacant then spelling.dropRight 1 else spelling), vacant)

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
