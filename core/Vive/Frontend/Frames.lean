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

/-- Share field lookups for state and expose clauses.
    Vacant fields stay in declaration order for diagnostics. -/
structure Inventory where
  known : String → Bool
  words : String → Bool
  vacant : List Field

def inventory (fields : List Field) (uses : Nat × Nat := (0,0)) : Inventory :=
  keys uses.1 (fun _ => true) fun known =>
    keys uses.2 (·.type == some "word") fun words => ⟨known,words,fields.filter (·.type.isNone)⟩
where
  @[inline] keys (count : Nat) (accept : Field → Bool) (read : (String → Bool) → Inventory) :=
    if count ≤ 1 then read fun n => fields.any fun s => s.name == n && accept s
    else Analysis.withMembers count (fields.filterMap fun s => if accept s then some s.name else none) read

def Inventory.check (slots : Inventory) (frame : String) (names : List String) (expose := false) : Result Unit := do
  Identifier.distinct "frame field" names (fun n => s!"{frame}.{n}")
  if names.all (if expose then slots.words else slots.known) then return ()
  throw <| match names.find? (!slots.known ·) with
    | some n => s!"unknown frame field '{frame}.{n}'"
    | none => "only word fields can be exposed as arguments"

def clause (f : Frame) (words : List String) (slots := inventory f.fields) : Result Frame := do
  match words with
  | "expose" :: names =>
    let exposed := f.exposed ++ names
    slots.check f.name exposed true
    return {f with exposed}
  | "state" :: name :: names =>
    let _ ← SourceSlots.identifier name
    slots.check f.name names
    if let some field := Analysis.withMembers slots.vacant.length names (fun live => slots.vacant.find? (live ·.name)) then
      throw s!"state '{name}' cannot make vacant field '{field.name}' live"
    if name == "empty" || f.states.any (·.1 == name) then throw s!"duplicate frame state '{name}'"
    return {f with states := (name, names) :: f.states}
  | _ => throw "expected 'expose <fields>' or 'state <name> <live fields>'"

end Vive.FrameSyntax
