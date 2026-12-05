import Vive.Core.Optimize.OutputCommit
import Vive.Core.Optimize.RecordFields.Transfer

namespace Vive.Core.RecordFields

/-- Only pack/unpack may touch the root. While it is occupied, no
    instruction can reuse its proposed subobjects as unrelated locals.
    Checked occupancy already accounts for joins and backedges. -/
private def usesAgree (p : CheckedProc) (plan : Plan) (locals : Std.HashSet Nat) : Bool := Id.run do
  let mut closes := false
  for h : pc in [:p.code.size] do
    let .step op .. := p.code[pc] | continue
    match op with
    | .unpack src fields =>
      if src == plan.root then
        unless fields == plan.fields do return false
        continue
    | .pack dst fields =>
      if dst == plan.root then
        unless fields == plan.fields do return false
        closes := true
        continue
    | _ => pure ()
    unless SlotUse.disjoint plan.root op do return false
    if p.occupiedAt pc plan.root then
      let touched := op.foldOperands false (fun hit _ i => hit || locals.contains i)
        (fun hit a => hit || match a with | .reg i => locals.contains i | .lit _ => false)
      if touched then return false
  return closes

/-- An unpacked product is vacant until its fields return. When both
    exits restore those fields, their local loans can use the caller's
    subobjects for the whole interval. -/
def select (program : Checked) (p : CheckedProc) (lowWords : List Nat) : Option Plan := do
  guard (p.occupancy.size == p.code.size && p.decl.args.any fun s => s.live && (s.ty matches .named ..))
  let start := p.decl.args.length
  let (root,fields) ← p.code.findSome? fun instr => match instr with
    | .step (.unpack i fields) .. => if i < start then some (i,fields) else none
    | _ => none
  let input := p.decl.args[root]!
  let .named name _ := input.ty | none
  guard (input.live && p.decl.liveOnExit true input && p.decl.liveOnExit false input)
  let record ← program.records.find? (·.name == name)
  guard (record.cases.isEmpty && !record.isResource && !record.isHostOwned &&
    record.anchor.isNone && record.pairedFields.isNone && !OutputCommit.carriesLoan input)
  let mut locals := Std.HashSet.ofList fields
  guard (!fields.isEmpty && locals.size == fields.length &&
    fields.all (start ≤ ·) && !lowWords.any locals.contains)
  -- A loan of another input is independent. A returned loan might
  -- expose storage beyond the closing pack.
  guard (!p.decl.args.any fun s => s.roots.contains input.name || (!s.live && OutputCommit.carriesLoan s))
  for (s,i) in p.decl.locals.zipIdx start do
    if locals.contains i then
      guard (s.placeHome.isNone && s.byteSource.isNone && !OutputCommit.carriesLoan s)
    else if s.placeHome.any (fun home => locals.contains home.1) then
      locals := locals.insert i
  let plan := { root, fields : Plan }
  guard (usesAgree p plan locals)
  return plan

private def transferable (program : Checked) (ty : Ty) : Bool :=
  if OutputCommit.descriptor ty then true else
  match ty with
  | .named name _ => (program.records.find? (·.name == name)).any (·.isResource)
  | _ => false

private def forwarded? (program : Checked) (p callee : CheckedProc) (opens : List Plan)
    (args lowWords : List Nat) (yes no : Nat) (plan : Plan) : Option Plan := do
  let [field] := plan.fields | none
  let root := plan.root
  let input ← p.decl.args[root]?
  let .named name params := input.ty | none
  let record ← program.records.find? (·.name == name)
  let [member] := record.fieldsAt params | none
  guard (input.live && !record.isHostOwned && record.anchor.isNone && record.pairedFields.isNone &&
    transferable program member.ty && p.decl.args.length ≤ field && !lowWords.contains field)
  guard (plan.separate opens field)
  guard (!args.contains root && args.count field == 1)
  let pos ← args.findIdx? (· == field)
  let formal ← callee.decl.args[pos]?
  guard (formal.live && formal.ty == member.ty)
  guard (transferTail p input root field yes (callee.decl.liveOnExit true formal) false p.code.size &&
    transferTail p input root field no (callee.decl.liveOnExit false formal) false p.code.size)
  return plan

/-- A vacant nominal output can back its producing local only when the caller's
    success suffix closes it and every producer preserves its bytes on refusal. -/
private def result? (program : Checked) (p callee : CheckedProc) (opens : List Plan)
    (args : List Nat) (yes no root : Nat) (output : Slot) : Option Plan := do
  guard (!output.live && p.decl.liveOnExit true output && !p.decl.liveOnExit false output)
  let .named name params := output.ty | none
  let record ← program.records.find? (·.name == name)
  let [member] := record.fieldsAt params | none
  guard (!record.isHostOwned && record.anchor.isNone && record.pairedFields.isNone && OutputCommit.descriptor member.ty)
  let field ← p.code.findSome? fun instr => match instr with
    | .step (.pack dst [i]) .. => if dst == root then some i else none
    | _ => none
  guard (p.decl.args.length ≤ field && opens.all (fun q => q.root != field && !q.fields.contains field &&
    q.root != root && !q.fields.contains root) && !args.contains root && args.count field == 1)
  let pos ← args.findIdx? (· == field)
  let formal ← callee.decl.args[pos]?
  guard (!formal.live && formal.ty == member.ty && OutputCommit.returnsOk p yes p.code.size &&
    transferTail p output root field yes true false p.code.size &&
    transferTail p output root field no false false p.code.size)
  guard (OutputCommit.preservesOnRefusal program callee.decl.name pos)
  return ⟨root,[field]⟩

/-- Forward independent, checked input and result fields to the wrapper's
    single ordinary call. Each field occupies its own caller subobject. -/
def plans (program : Checked) (p : CheckedProc) (lowWords : List Nat) : List Plan := Id.run do
  if let some plan := select program p lowWords then return [plan]
  let mut opens := []
  for pc in [:p.code.size] do
    match p.code[pc]! with
    | .step (.unpack root fields) yes _ =>
      unless yes == pc+1 do return []
      opens := ⟨root,fields⟩ :: opens
    | .step (.call name _ args []) yes no =>
      let outputs := p.decl.args.zipIdx.filter fun (s,_) => !s.live && (s.ty matches .named ..)
      if (opens.isEmpty && outputs.isEmpty) || p.decl.args.any OutputCommit.carriesLoan then return []
      let some callee := program.findProc? name | return []
      if callee.decl.nativeLeaf.isSome || callee.decl.args.any OutputCommit.carriesLoan then return []
      let inputs := opens.filterMap (forwarded? program p callee opens args lowWords yes no)
      let results := outputs.filterMap fun (s,i) => result? program p callee opens args yes no i s
      return inputs ++ results
    | _ => return []
  return []

end Vive.Core.RecordFields
