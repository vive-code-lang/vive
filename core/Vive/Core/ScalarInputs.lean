import Vive.Core.FieldProjection
import Vive.Core.SourceScope
import Vive.Core.ScalarInputs.Forwarding
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.ValueInputs

namespace Vive.Core.ScalarInputs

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

/-- On refusal, find the operation that failed the same preservation test in
    the forwarding graph. Report its location even if the write is in a helper. -/
private def writeOrigin (program : Checked) (proc : CheckedProc) (i : Nat) : String := Id.run do
  let formals := forwardingPlan program (proc.decl.name,i)
  for (name,pos) in formals.reverse do
    let some worker := program.findProc? name | continue
    let some pc := worker.code.findIdx? (fun op => !permits formals pos op) | continue
    let line := worker.decl.body[pc]!
    let input := worker.decl.args[pos]!.name
    return s!"'{line.words.head!}' at {line.location} may write '{input}' in '{name}'."
  return s!"'{proc.decl.name}' may write its entry value."

/-- Ordinary logical scalar inputs retain their entry values on both exits.
    Explicit Core procedures carry no requests. Non-scalars keep their existing
    resource/view rules; abstract parameters are checked again in concrete views. -/
def checkRequiredReadOnly (program : Checked) : Result Unit := do
  for proc in program.procs do
    for i in proc.decl.requiredReadOnly do
      let some input := proc.decl.args[i]? |
        throw s!"{proc.decl.location}: invalid logical readonly input position {i}"
      unless input.live do
        throw s!"{proc.decl.location}: logical readonly input '{input.name}' must be live"
      if input.ty.isScalar && !acceptsReadOnly program proc i then
        throw s!"{input.location.getD proc.decl.location}: logical input '{input.name}' requires edit. {writeOrigin program proc i} Declare 'edit {input.name}' to update it or 'val {input.name}' to work on a copy."

private def requireReadOnly (p : Checked) (target : CheckedProc) (position : Nat) (actual : String) : Result Unit :=
  let accepted := acceptsReadOnly p target position
  if accepted then .ok ()
  else .error s!"{actual} requires a verified read-only scalar parameter. '{target.decl.name}.{target.decl.args[position]!.name}' may write back. {writeOrigin p target position} Supply a distinct writable place for this argument."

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
