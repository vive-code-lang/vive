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
  Identifier.distinct "frame field" (fields.map Field.name) (fun n => s!"{name}.{n}")
  return ⟨← SourceSlots.identifier name, origin, fields, [], []⟩

def Frame.checkMembers (f : Frame) (names : List String) : Result Unit := do
  Identifier.distinct "frame field" names (fun n => s!"{f.name}.{n}")
  if let some missing := names.find? (fun n => !f.fields.any (·.name == n)) then
    throw s!"unknown frame field '{f.name}.{missing}'"

def clause (f : Frame) (words : List String) : Result Frame := do
  match words with
  | "expose" :: names =>
    let exposed := f.exposed ++ names
    f.checkMembers exposed
    unless exposed.all (fun n => f.fields.any (fun s => s.name == n && s.kind == .word)) do
      throw "only word fields can be exposed as arguments"
    return {f with exposed}
  | "state" :: name :: names =>
    discard <| SourceSlots.identifier name
    f.checkMembers names
    if let some field := f.fields.find? (fun x => names.contains x.name && x.kind == .vacant) then
      throw s!"state '{name}' cannot make vacant field '{field.name}' live"
    if name == "empty" || f.states.any (·.1 == name) then throw s!"duplicate frame state '{name}'"
    return {f with states := (name, names) :: f.states}
  | _ => throw "expected 'expose <fields>', 'state <name> <live fields>' or 'end'"

end Vive.FrameSyntax
