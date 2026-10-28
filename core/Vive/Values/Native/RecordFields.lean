import Vive.Values.SlotUse

namespace Vive.Values.Native.RecordFields

/-- While a checked input record is open, its local fields can occupy the
    caller's original storage. A closing pack must restore the same order. -/
structure Plan where
  root : Nat
  fields : List Nat

def Plan.field? (plan : Plan) (slot : Nat) : Option Nat :=
  plan.fields.findIdx? (· == slot)

private def ownsStorage : Ty → Bool
  | .owner | .slots _ | .buf _ => true
  | _ => false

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
  guard (members.any (fun f => ownsStorage f.ty) &&
    members.all (fun f => f.ty == .word || ownsStorage f.ty))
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

end Vive.Values.Native.RecordFields
