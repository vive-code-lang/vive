import Vive.Values.Native.OutputCommit

namespace Vive.Values.Native.RecordFields

/-- While a checked input record is open, its local fields can occupy the
    caller's original storage. A closing pack must restore the same order. -/
structure Plan where
  root : Nat
  fields : List Nat

def Plan.field? (plan : Plan) (slot : Nat) : Option Nat :=
  plan.fields.findIdx? (· == slot)

private def terminal (p : CheckedProc) (pc : Nat) : Bool :=
  match p.code[pc]? with
  | some (.ret _) => true
  | _ => false

private def bodyAllows (p : CheckedProc) (plan : Plan) : Instr → Bool
  | .step op yes no =>
    yes != 0 && no != 0 &&
    match op with
    | .pack dst fields =>
      if dst == plan.root then fields == plan.fields && terminal p yes
      else SlotUse.disjoint plan.root op
    | .borrowLocal _ src | .borrowField _ src _ =>
      !plan.fields.contains src && SlotUse.disjoint plan.root op
    | _ => SlotUse.disjoint plan.root op
  | .jump dst => dst != 0
  | _ => true

def select (program : Checked) (p : CheckedProc) (lowWords : List Nat) : Option Plan := do
  let .step (.unpack root fields) yes no ← p.code[0]? | none
  let input ← p.decl.args[root]?
  let .named name args := input.ty | none
  guard (input.live && p.decl.liveOnExit true input && p.decl.liveOnExit false input)
  let record ← program.records.find? (·.name == name)
  guard (!record.isResource && !record.isHostOwned && record.anchor.isNone && record.pairedFields.isNone)
  let members := record.fieldsAt args
  guard (members.any (fun f => OutputCommit.descriptor f.ty) &&
    members.all (fun f => f.ty == .word || OutputCommit.descriptor f.ty))
  guard (yes != 0 && no != 0 && fields.length == members.length && fields == fields.eraseDups &&
    fields.all (fun i => p.decl.args.length ≤ i && !lowWords.contains i))
  -- A returned view could expose the field's address across the closing pack.
  guard (!p.decl.args.any (fun s => s.ty.isBorrowed || s.loanFrom == some input.name ||
    s.otherOrigins.contains input.name || s.secondView == some input.name))
  let plan := { root, fields : Plan }
  for pc in [1:p.code.size] do
    guard (bodyAllows p plan p.code[pc]!)
  guard (p.code.any fun i => match i with
    | .step (.pack dst _) .. => dst == root
    | _ => false)
  return plan

/-- Track whether the field is still held by the local or has been repacked
    in the original input. Other outputs can receive the resident once. -/
def packedState (root field dst : Nat) (fields : List Nat) (resident restored : Bool) : Option (Bool × Bool) :=
  if dst == field || fields.contains root then none
  else if dst == root then
    if resident && fields == [field] then some (false,true) else none
  else if fields.contains field then
    if resident && fields.count field == 1 then some (false,restored) else none
  else some (resident,restored)

/-- After the checked call, only record construction and control transfers may
    observe a projected local. Its original root is restored precisely on the
    exits that retain that input. A vacant resident is never read again. -/
def transferTail (p : CheckedProc) (input : Slot) (root field pc : Nat) (resident restored : Bool) : Nat → Bool
  | 0 => false
  | fuel+1 =>
    match p.code[pc]? with
    | some (.ret ok) => !resident && restored == p.decl.liveOnExit ok input
    | some (.jump next) => transferTail p input root field next resident restored fuel
    | some (.step (.pack dst fields) yes _) =>
      (packedState root field dst fields resident restored).any fun state =>
        transferTail p input root field yes state.1 state.2 fuel
    | _ => false

private def transferable (program : Checked) (ty : Ty) : Bool :=
  if OutputCommit.descriptor ty then true else
  match ty with
  | .named name _ => (program.records.find? (·.name == name)).any (·.isResource)
  | _ => false

def Plan.separate (plan : Plan) (opens : List Plan) (field : Nat) : Bool :=
  opens.countP (·.root == plan.root) == 1 && opens.all (fun q => q.root == plan.root ||
    (q.root != field && !q.fields.contains plan.root && !q.fields.contains field))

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
      if callee.decl.foreignSymbol.isSome || callee.decl.args.any OutputCommit.carriesLoan then return []
      let inputs := opens.filterMap (forwarded? program p callee opens args lowWords yes no)
      let results := outputs.filterMap fun (s,i) => result? program p callee opens args yes no i s
      return inputs ++ results
    | _ => return []
  return []

end Vive.Values.Native.RecordFields
