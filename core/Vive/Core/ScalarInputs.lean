import Vive.Core.FieldProjection
import Vive.Core.Instantiation.Callees
import Vive.Analysis.Reachable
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

/-- Byte ranges may be disjoint even when their descriptors forward the same
    bank. Save, pop, cleanup and a move can change that shared row. -/
private def touchesBank (slot : Nat) : Instr → Bool
  | .step (.bank (.save i _)) .. | .step (.bank (.restore _ i)) .. => i == slot
  | .step (.bank .cleanup) .. => true
  | .step (.move src dst) .. => src == slot || dst == slot
  | _ => false

/-- Follow only the formal receiving this row, substituting the caller's
    actual types before selecting a worker implementation. -/
private def requireSharedBank (p : Checked) (target : ProcInstance × Nat) (actual : String) : Result Unit := do
  discard <| Analysis.Reachable.reachableFromRoots [target] fun (inst,i) => do
    let proc ← p.procedure inst.name
    let conflict := fun reason => s!"repeated byte slot '{actual}' shares its auxiliary bank with '{inst.name}.{proc.decl.args[i]!.name}'. {reason}"
    if proc.decl.isMethod then throw (conflict "The worker implementation is unresolved.")
    if let some (.linked worker) := proc.decl.nativeLeaf then
      if worker.byteBankWrites.contains i then throw (conflict "The linked worker may change that bank.")
    let mut next := []
    for (instr,pc) in ← proc.reachable do
      if touchesBank i instr then
        let line := proc.decl.body[pc]!
        throw (conflict s!"'{line.words.head!}' at {line.location} may change that bank.")
      if let .step (.call name types args _) .. := instr then
        if args.contains i then
          let child ← p.selectMethod (ProcInstance.ofCall name types (proc.decl.params.zip inst.types))
          for (slot,j) in args.zipIdx do
            if slot == i then next := (child,j) :: next
    return next

/-- Published concrete workers use the same permission check as source.
    Unrelated private saves need no exclusive bank from the caller. -/
def byteBankWrites (p : Checked) (proc : CheckedProc) (banked : Bool) : List Nat :=
  if !banked then [] else
    proc.decl.args.zipIdx.filterMap fun (s,i) =>
      if s.ty.isByteView && !(requireSharedBank p (⟨proc.decl.name,[]⟩,i) s.name).isOk then some i else none

private def candidateCalls (caller : CheckedProc) (slotCount firstLiteral : Nat) : List (Nat × ProcInstance × List Nat) := Id.run do
  let mut calls := []
  for h : pc in [:caller.code.size] do
    if let .step (.call name types args _) .. := caller.code[pc] then
      unless args.Nodup && (slotCount == firstLiteral || args.all (· < firstLiteral)) do
        calls := (pc, ⟨name,types⟩, args) :: calls
  return calls.reverse

/-- Repeated positions and literals have no separate caller places available
    for writeback. Once a resolved parameter is verified, every call in this
    checked program can use that result. -/
def checkCalls (program : Checked) (sources : List Proc) : Result Unit := do
  let mut verified : Std.HashSet (ProcInstance × Nat) := {}
  let slotCount := fun (decl : Proc) => decl.args.length + decl.locals.length
  for (caller, source) in program.procs.zip sources do
    let firstLiteral := slotCount source
    let calls := candidateCalls caller (slotCount caller.decl) firstLiteral
    if calls.isEmpty then continue
    let slots := (ValueInputs.bodyScope caller.decl).slots.toArray
    for (pc, inst, args) in calls do
      let selected := args.zipIdx.filter fun (slot, _) =>
        let actual := slots[slot]!
        (slot ≥ firstLiteral && FieldProjection.isActual actual.name && !actual.ty.isBorrowed) ||
          (actual.ty.isScalar && slot ≥ firstLiteral && isLiteralSlot actual.name) ||
          ((actual.ty.isScalar || actual.ty.isByteView) && args.count slot > 1)
      if selected.isEmpty then continue
      let target ← program.procedure inst.name
      for (slot, position) in selected do
        let key := (inst, position)
        if verified.contains key then continue
        let actual := slots[slot]!
        let checked := if actual.ty.isByteView then requireSharedBank program key actual.name else
          let what := if FieldProjection.isActual actual.name then actual.name
            else if slot ≥ firstLiteral then "a word literal" else s!"repeated '{actual.name}'"
          requireReadOnly program target position what
        problemAt caller.decl.body[pc]!.location checked
        verified := verified.insert key

end Vive.Core.ScalarInputs
