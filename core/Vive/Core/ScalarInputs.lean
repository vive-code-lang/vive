import Vive.Core.WordLiteral
import Vive.Core.ByteLiterals
import Vive.Core.FieldProjection
import Vive.Core.SourceScope
import Vive.Core.ScalarInputs.Forwarding
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.ValueInputs

namespace Vive.Core.ScalarInputs

/-- Materialize each distinct literal in an unspellable local at entry. Branches
    to the original first line skip that prelude, and the caller's instructions
    keep their original source locations. Checked calls cannot write this local. -/
def expandLiterals (d : Proc) : Result Proc := do
  let hasLiteral := d.body.any fun line => match line.words with
    | "call" :: _ :: actuals => actuals.any fun token => token.front.isDigit || token.front == '"'
    | _ => false
  unless hasLiteral do return d
  let mut values : Array UInt64 := #[]
  let mut byteSlots : Array Slot := #[]
  let mut body := #[]
  for line in d.body do
    match line.words with
    | "call" :: callee :: rest =>
      let (actuals, suffix) := rest.span (fun s => s != "?" && s != "->" && s != "else")
      let mut names := #[]
      for actual in actuals do
        if actual.front == '"' then
          let data ← problemAt line.location (ByteLiterals.decode actual)
          let (name, slots) := ByteLiterals.bind byteSlots data line.location
          byteSlots := slots
          names := names.push name
        else if let some value ← problemAt line.location (wordLiteral? actual) then
          unless values.contains value do values := values.push value
          names := names.push (literalSlot value)
        else names := names.push actual
      body := body.push { line with words := "call" :: callee :: (names.toList ++ suffix) }
    | _ => body := body.push line
  if values.isEmpty && byteSlots.isEmpty then return d
  let slots : List Slot := values.toList.map fun value =>
    { name := literalSlot value, ty := .word, location := some d.location }
  if d.slots.any (fun slot => isLiteralSlot slot.name) || d.body.any (fun line => line.words.any isLiteralSlot) then
    throw "reserved call literal name in procedure"
  let initializers : Array Line := values.map fun value =>
    { location := d.location, words := ["set", literalSlot value, toString value] }
  return { d with
    locals := d.locals ++ byteSlots.toList ++ slots
    body := initializers ++ body
    labels := d.labels.map fun (label, pc) => (label, pc + values.size) }

/-- Callable language-level permission also covers scalars carried in an
    address ABI. A published worker owns the evidence for its formals. -/
def acceptsReadOnly (p : Checked) (target : CheckedProc) (i : Nat) : Bool := Id.run do
  if let some (.linked w) := target.decl.nativeLeaf then return w.readOnly.contains i
  if target.decl.nativeLeaf.isSome then return Foreign.retainedInput target.decl i
  if preserves p target i then return true
  unless p.procs.any (fun q => q.decl.nativeLeaf matches some (.linked _)) do return false
  let key := (target.decl.name,i)
  let formals := forwardingPlan p key
  return formals.contains key && formals.all fun pair =>
    match (p.findProc? pair.1).bind (·.decl.nativeLeaf) with
    | some (.linked w) => w.readOnly.contains pair.2
    | _ => validates p formals pair

private def requireReadOnly (p : Checked) (target : CheckedProc) (position : Nat) (actual : String) : Result Unit :=
  let accepted := acceptsReadOnly p target position
  if accepted then .ok ()
  else .error s!"{actual} requires a verified read-only scalar parameter. '{target.decl.name}.{target.decl.args[position]!.name}' may write back"

private def candidateCalls (caller : CheckedProc) (slotCount firstLiteral : Nat) : List (Nat × String × List Nat) := Id.run do
  let mut calls := []
  for h : pc in [:caller.code.size] do
    if let .step (.call name _ args _) .. := caller.code[pc] then
      unless args.Nodup && (slotCount == firstLiteral || args.all (· < firstLiteral)) do
        calls := (pc, name, args) :: calls
  return calls.reverse

/-- Repeated positions and literals have no separate caller places available
    for writeback. Once a resolved parameter is verified, every call in this
    checked program can use that result. -/
def checkCalls (program : Checked) (sources : List Proc) : Result Unit := do
  let mut verified : Std.HashSet Formal := {}
  let slotCount := fun (decl : Proc) => decl.args.length + decl.locals.length
  for (caller, source) in program.procs.zip sources do
    let firstLiteral := slotCount source
    let calls := candidateCalls caller (slotCount caller.decl) firstLiteral
    if calls.isEmpty then continue
    let slots := (ValueInputs.bodyScope caller.decl).slots.toArray
    for (pc, name, args) in calls do
      let selected := args.zipIdx.filter fun (slot, _) =>
        let actual := slots[slot]!
        (slot ≥ firstLiteral && FieldProjection.isActual actual.name && !actual.ty.isBorrowed) ||
          (actual.ty.isScalar && ((slot ≥ firstLiteral && isLiteralSlot actual.name) || args.count slot > 1))
      if selected.isEmpty then continue
      let some target := program.findProc? name | throw s!"unknown procedure '{name}'"
      for (slot, position) in selected do
        let key := (name, position)
        if verified.contains key then continue
        let actual := slots[slot]!.name
        let what := if FieldProjection.isActual actual then actual
          else if slot ≥ firstLiteral then "a word literal" else s!"repeated '{actual}'"
        problemAt caller.decl.body[pc]!.location (requireReadOnly program target position what)
        verified := verified.insert key

end Vive.Core.ScalarInputs
