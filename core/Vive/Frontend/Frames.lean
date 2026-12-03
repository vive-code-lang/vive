import Vive.SourceSlots

/-! Read named frame declarations and their exposed fields and states. -/
namespace Vive.FrameSyntax

abbrev Result := Except String

open SourceSlots (Field)

structure Frame where
  name : String
  origin : String
  fields : List Field
  exposed : List String := []
  states : List (String × List String) := []
  deriving Inhabited, Repr

def declare (origin name : String) (spec : List String) : Result Frame := do
  let fields ← spec.mapM SourceSlots.parse
  if fields.isEmpty then throw "a frame needs at least one field"
  unless Vive.allDistinct (fields.map Field.name) do throw s!"duplicate field in frame {name}"
  return ⟨← SourceSlots.identifier name, origin, fields, [], []⟩

def clause (f : Frame) (words : List String) : Result Frame := do
  let members := fun (xs : List String) => do
    unless Vive.allDistinct xs && xs.all (fun n => f.fields.any (·.name == n)) do
      throw s!"unknown or repeated field in frame {f.name}"
  match words with
  | "expose" :: names =>
    let exposed := f.exposed ++ names
    members exposed
    unless exposed.all (fun n => f.fields.any (fun s => s.name == n && s.kind == .word)) do
      throw "only word fields can be exposed as arguments"
    return {f with exposed}
  | "state" :: name :: names =>
    discard <| SourceSlots.identifier name
    members names
    if let some field := f.fields.find? (fun x => names.contains x.name && x.kind == .vacant) then
      throw s!"state '{name}' cannot make vacant field '{field.name}' live"
    if name == "empty" || f.states.any (·.1 == name) then throw s!"duplicate frame state '{name}'"
    return {f with states := (name, names) :: f.states}
  | _ => throw "expected 'expose <fields>', 'state <name> <live fields>' or 'end'"

end Vive.FrameSyntax
