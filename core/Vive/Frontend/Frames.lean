import Vive.SourceSlots
import Vive.Analysis.Membership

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
  /-- Source lookup uses the issued key. The field grant retains its original name and owner. -/
  key : String := name
  deriving Inhabited, Repr

def declare (origin name : String) (spec : List String) : Result Frame := do
  let fields ← spec.mapM SourceSlots.parse
  if fields.isEmpty then throw "a frame needs at least one field"
  Identifier.distinct "frame field" (fields.map Field.name) (fun n => s!"{name}.{n}")
  let name ← SourceSlots.identifier name
  return {name,origin,fields}

def Frame.checkMembers (f : Frame) (names : List String) (expose := false) : Result Unit := do
  Identifier.distinct "frame field" names (fun n => s!"{f.name}.{n}")
  let allowed := fun (s : Field) => !expose || s.type == some "word"
  let valid := if names.tail.isEmpty then
      names.all fun n => f.fields.any fun s => s.name == n && allowed s
    else
      let keys := f.fields.filterMap fun s => if allowed s then some s.name else none
      Analysis.withMembers names.length keys names.all
  unless valid do
    if let some missing := names.find? (fun n => !f.fields.any (·.name == n)) then
      throw s!"unknown frame field '{f.name}.{missing}'"
    throw "only word fields can be exposed as arguments"

def clause (f : Frame) (words : List String) : Result Frame := do
  match words with
  | "expose" :: names =>
    let exposed := f.exposed ++ names
    f.checkMembers exposed true
    return {f with exposed}
  | "state" :: name :: names =>
    discard <| SourceSlots.identifier name
    f.checkMembers names
    let vacant := f.fields.filter (·.type.isNone)
    if let some field := Analysis.withMembers vacant.length names (fun live => vacant.find? (live ·.name)) then
      throw s!"state '{name}' cannot make vacant field '{field.name}' live"
    if name == "empty" || f.states.any (·.1 == name) then throw s!"duplicate frame state '{name}'"
    return {f with states := (name, names) :: f.states}
  | _ => throw "expected 'expose <fields>' or 'state <name> <live fields>'"

end Vive.FrameSyntax
