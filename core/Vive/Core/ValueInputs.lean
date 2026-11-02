import Vive.Core.IR
import Vive.Core.StagedResults

namespace Vive.Core.ValueInputs

private def incoming (name : String) := s!"(value input {name})"
private def copySlot (name : String) := s!"(value copy {name})"

/-- Give each new value binding private storage. Labels skip the entry copies on a back edge. -/
private def copyInputs (d : Proc) (names : List String) : Result Proc := do
  let mut copies : Array Slot := #[]
  let mut init : Array Line := #[]
  for name in names do
    let some arg := d.args.find? (·.name == name) | throw s!"unknown value parameter '{name}'"
    unless arg.live && (arg.ty == .word || arg.ty == .boolean || (arg.ty matches .host _)) do
      throw s!"value parameter '{name}' must be a live word or immutable host value"
    copies := copies.push { arg with name := copySlot name, live := false }
    init := init.push { location := d.location, words := [if arg.ty == .word then "set" else "copy input", name, incoming name] }
  let retain := fun (exits : List String) => exits ++ names.filter (!exits.contains ·)
  return { d with
    locals := d.locals ++ copies.toList
    body := init ++ d.body
    labels := d.labels.map fun (label, pc) => (label, pc + init.size)
    yes := retain d.yes
    no := retain d.no }

def expand (d : Proc) : Result Proc := do
  let d ← StagedResults.expand d
  if d.valueInputs.isEmpty then return d
  if d.foreignSymbol.isSome then throw "a value parameter requires a checked procedure body"
  let reserved := fun (s : String) => "(value input ".isPrefixOf s || "(value copy ".isPrefixOf s
  if d.slots.any (fun s => reserved s.name) || d.body.any (fun l => l.words.any reserved) then
    throw "reserved value parameter name in procedure"
  copyInputs d d.valueInputs

/-- Authored bindings have already been expanded when the checker adds fresh child bounds. -/
def addGenerated (d : Proc) (names : List String) : Result Proc :=
  copyInputs {d with valueInputs := d.valueInputs ++ names} names

/-- Only the body's slot lookup sees the private copies under their source names.
    Declaration projection and calls use the original public formal names. -/
def bodyScope (d : Proc) : Proc := Id.run do
  if d.valueInputs.isEmpty && d.stagedResults.isEmpty then return d
  let formal := fun (name : String) =>
    if d.valueInputs.contains name then incoming name
    else if d.stagedResults.contains name then StagedResults.destination name
    else name
  let locals := d.locals.map fun s =>
    let name := (d.valueInputs.find? (fun name => copySlot name == s.name)).orElse fun _ =>
      d.stagedResults.find? (fun name => StagedResults.workingSlot name == s.name)
    match name with
    | some name => { s with name }
    | none => s
  return { d with
    args := d.args.map (fun s =>
      let binding := if d.valueInputs.contains s.name then some (.value s.name)
        else if d.stagedResults.contains s.name then some (.result s.name) else s.binding
      {s with name := formal s.name, binding})
    locals
    yes := d.yes.map formal
    no := d.no.map formal }

/-- The caller's retained word sits outside the body-visible copies. -/
def retained (d : Proc) (i : Nat) := d.args[i]?.any fun s =>
  (s.binding matches some (.value _)) || d.valueInputs.contains s.name

/-- Omitted operands bind source formals in declaration order, including a
    private by-value copy or staged result when checking its body. -/
def bindings (d : Proc) : List String := d.args.map fun s =>
  (s.binding.map FormalBinding.name).getD s.name

/-- Restore the source names after a specialized body has been rechecked.
    Its concrete slot types, generated locals and instruction indices stay intact. -/
def publicScope (specialized source : Proc) : Proc :=
  { specialized with
    args := (specialized.args.zip source.args).map fun (arg, formal) => { arg with name := formal.name, binding := formal.binding }
    locals := specialized.locals.map fun s =>
      if source.valueInputs.contains s.name then { s with name := copySlot s.name }
      else if source.stagedResults.contains s.name then { s with name := StagedResults.workingSlot s.name }
      else s
    yes := source.yes
    no := source.no
    valueInputs := source.valueInputs
    stagedResults := source.stagedResults }

end Vive.Core.ValueInputs
