import Vive.Core.Optimize.OutputCommit
import Vive.Core.Optimize.RecordFields.Transfer

namespace Vive.Core.RecordFields

/-- Each selected nominal root owns an ordered list of disjoint locals. -/
abbrev Mapping := Std.HashMap Nat (List Nat)

def products (program : Checked) : Thunk (Std.HashSet String) := Thunk.mk fun _ =>
  program.records.foldl (fun names r =>
    if r.cases.isEmpty && !r.isResource && !r.isHostOwned && r.anchor.isNone && r.pairedFields.isNone then
      names.insert r.name else names) {}

/-- Visit each operand once for all open records. A root is touched only
    by its matching unpack and pack. A local may use its home only while
    the root is vacant, including at control-flow joins and backedges. -/
private def checkUses (p : CheckedProc) (candidates : Mapping) (owner : Array (Option Nat)) : Mapping := Id.run do
  let mut keep := candidates
  let mut closed : Std.HashSet Nat := {}
  for h : pc in [:p.code.size] do
    let .step op .. := p.code[pc] | continue
    match op with
    | .unpack i fields | .pack i fields =>
      if candidates[i]? == some fields then
        if op matches .pack .. then closed := closed.insert i
        continue
    | .bank _ | .protocol _ | .choice | .joinStart => return {}
    | _ => pure ()
    let touch (plans : Mapping) (i : Nat) :=
      match owner[i]! with
      | some root => if i == root || p.occupiedAt pc root then plans.erase root else plans
      | none => plans
    keep := op.foldOperands keep (fun plans _ => touch plans)
      (fun plans arg => match arg with | .reg i => touch plans i | .lit _ => plans)
    if keep.isEmpty then return {}
  return keep.filter fun i _ => closed.contains i

/-- Independently select the products whose locals can use the caller's
    storage. A partition or unforwardable edit does not hide other inputs. -/
private def retained (types : Thunk (Std.HashSet String)) (p : CheckedProc) (lowWords : List Nat) : Mapping := Id.run do
  if p.occupancy.size != p.code.size || !p.decl.args.any (fun s => s.live && (s.ty matches .named ..)) then return {}
  let start := p.decl.args.length
  let mut opened : Mapping := {}
  for ins in p.code do
    if let .step (.unpack i fields) .. := ins then
      if i < start && !fields.isEmpty then opened := opened.insert i fields
  if opened.isEmpty then return {}
  -- Returned loans can expose field storage after the closing pack.
  if p.decl.args.any (fun s => !s.live && OutputCommit.carriesLoan s) then return {}
  let loans := Std.HashSet.ofList (p.decl.args.flatMap Slot.roots)
  let yes := Std.HashSet.ofList p.decl.yes
  let no := Std.HashSet.ofList p.decl.no
  let low := Std.HashSet.ofList lowWords
  let slots := p.decl.slots.toArray
  let mut candidates : Mapping := {}
  let mut owner : Array (Option Nat) := Array.replicate slots.size none
  for (input,root) in p.decl.args.zipIdx do
    let some fields := opened[root]? | continue
    let .named name _ := input.ty | continue
    unless input.live && yes.contains input.name && no.contains input.name &&
      !loans.contains input.name && !OutputCommit.carriesLoan input && types.get.contains name do continue
    unless fields.all (fun i => start ≤ i && !low.contains i && owner[i]!.isNone &&
      slots[i]!.placeHome.isNone && slots[i]!.byteSource.isNone && !OutputCommit.carriesLoan slots[i]!) do continue
    candidates := candidates.insert root fields
    owner := owner.set! root (some root)
    for i in fields do owner := owner.set! i (some root)
  if candidates.isEmpty then return {}
  for (s,i) in p.decl.locals.zipIdx start do
    if let some (parent,_) := s.placeHome then owner := owner.set! i owner[parent]!
  return checkUses p candidates owner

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
private def forwarded (program : Checked) (p : CheckedProc) (lowWords : List Nat) : List Plan := Id.run do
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

def plans (program : Checked) (types : Thunk (Std.HashSet String))
    (p : CheckedProc) (lowWords : List Nat) : Mapping :=
  let homes := retained types p lowWords
  if !homes.isEmpty then homes else
    (forwarded program p lowWords).foldl (fun m plan => m.insert plan.root plan.fields) {}

end Vive.Core.RecordFields
