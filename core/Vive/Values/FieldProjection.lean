import Vive.Values.IR.Program
import Vive.Identifier

namespace Vive.Values.FieldProjection

def field (records : List Record) (origin : String) (ty : Ty) (name : String) : Result (Nat × Ty) := do
  let .named recordName args := ty | throw "ref.field requires a reference to a record"
  let some r := findDecl? records Record.name recordName | throw s!"unknown record '{recordName}'"
  if r.isHostOwned then throw s!"opaque host type '{recordName}' has no projected fields"
  unless r.canReadFieldFrom (some origin) name do throw s!"record '{recordName}' is private to its module"
  let fields := r.fieldsAt args
  let some i := fields.findIdx? (·.name == name) | throw s!"'{recordName}' has no field '{name}'"
  return (i, fields[i]!.ty)

@[inline] def candidate (s : String) := s.utf8ByteSize ≥ 3 && s.contains '.'

def path? (s : String) : Option (String × List String) := do
  guard (candidate s)
  let root :: first :: rest := s.splitOn "." | none
  guard ((root :: first :: rest).all fun n => Identifier.valid n (allowHyphen := true))
  return (root, first :: rest)

def actual (s callee : String) (pc : Nat) := s!"field '{s}' for '{callee}' (instruction {pc})"

def isActual (name : String) := name.startsWith "field '"

def recordReceiver (p : Proc) (name : String) : Bool :=
  (p.slots.find? (·.name == name)).any fun slot =>
    match slot.ty with
    | .named .. | .ref (.named ..) => true
    | _ => false

/-- Emit a complete shared read before transferring any call arguments. Each
    field has its own privacy check; drop child references before their parents. -/
def read (records : List Record) (p : Proc) (line : Line) (root : String)
    (fields : List String) (dst : String) : Result Proc := do
  let some slot := p.slots.find? (·.name == root) | throw s!"unknown slot '{root}'"
  let plain := fun words => ({ location := line.location, words } : Line)
  let mut body := p.body
  let mut locals := #[]
  let mut drops := []
  let mut ty := slot.ty
  let mut parent := root
  let borrow := fun (label : String) (t : Ty) (i : Nat) =>
    ({ name := s!"reference to {label} (field read {p.body.size}.{i})",
       ty := Ty.ref t, location := some line.location } : Slot)
  match ty with
  | .ref elem => ty := elem
  | _ =>
    let view := borrow root ty locals.size
    locals := locals.push view
    body := body.push (plain ["ref.local", view.name, root])
    parent := view.name
    drops := [parent]
  for component in fields do
    let (_, childTy) ← field records p.origin ty component
    let view := borrow component childTy locals.size
    body := body.push (plain ["ref.field", view.name, parent, component])
    locals := locals.push view
    parent := view.name
    ty := childTy
    drops := parent :: drops
  unless ty == .word do throw s!"'{String.intercalate "." (root :: fields)}' is {ty.spelling}, expected word"
  -- An implicit actual joins the read-only call slots when ScalarInputs elaborates the body.
  let op := if isActual dst then "field input" else "ref.word"
  body := body.push (plain [op, dst, parent])
  for view in drops do body := body.push (plain ["drop", view])
  return { p with body, locals := p.locals ++ locals.toList }

end Vive.Values.FieldProjection
