import Vive.Values.IR

namespace Vive.Values.ValueInputs

private def incoming (name : String) := s!"(value input {name})"
private def copySlot (name : String) := s!"(value copy {name})"

/-- Give the private binding storage and retain the public word on either exit.
    Source labels point past the entry copies, including on a back edge. -/
def expand (d : Proc) : Result Proc := do
  if d.valueInputs.isEmpty then return d
  if d.foreignSymbol.isSome then throw "a value parameter requires a checked procedure body"
  let reserved := fun (s : String) => s.startsWith "(value input " || s.startsWith "(value copy "
  if d.slots.any (fun s => reserved s.name) || d.body.any (fun l => l.words.any reserved) then
    throw "reserved value parameter name in procedure"
  let mut copies : Array Slot := #[]
  let mut init : Array Line := #[]
  for name in d.valueInputs do
    let some arg := d.args.find? (·.name == name) | throw s!"unknown value parameter '{name}'"
    unless arg.live && arg.ty == .word do throw s!"value parameter '{name}' must be a live word"
    copies := copies.push { arg with name := copySlot name, live := false }
    init := init.push { location := d.location, words := ["set", name, incoming name] }
  let retain := fun (names : List String) => names ++ d.valueInputs.filter (!names.contains ·)
  return { d with
    locals := d.locals ++ copies.toList
    body := init ++ d.body
    labels := d.labels.map fun (label, pc) => (label, pc + init.size)
    yes := retain d.yes
    no := retain d.no }

/-- Only the body's slot lookup sees the private copies under their source names.
    Declaration projection and calls use the original public formal names. -/
def bodyScope (d : Proc) : Proc := Id.run do
  if d.valueInputs.isEmpty then return d
  let formal := fun (name : String) => if d.valueInputs.contains name then incoming name else name
  let locals := d.locals.map fun s =>
    match d.valueInputs.find? (fun name => copySlot name == s.name) with
    | some name => { s with name }
    | none => s
  return { d with
    args := d.args.map (fun s => { s with name := formal s.name })
    locals
    yes := d.yes.map formal
    no := d.no.map formal }

/-- Restore the source names after a specialized body has been rechecked.
    Its concrete slot types, generated locals and instruction indices stay intact. -/
def publicScope (specialized source : Proc) : Proc :=
  { specialized with
    args := (specialized.args.zip source.args).map fun (arg, formal) => { arg with name := formal.name }
    locals := specialized.locals.map fun s =>
      if source.valueInputs.contains s.name then { s with name := copySlot s.name } else s
    yes := source.yes
    no := source.no
    valueInputs := source.valueInputs }

end Vive.Values.ValueInputs
