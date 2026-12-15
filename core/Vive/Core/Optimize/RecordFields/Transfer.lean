import Vive.Core.IR.Program

namespace Vive.Core.RecordFields

/-- Each selected nominal root owns an ordered list of disjoint locals. -/
abbrev Mapping := Std.HashMap Nat (List Nat)

/-- The selected locals occupy fields of the caller's record in this order. -/
structure Plan where
  root : Nat
  fields : List Nat

/-- Track whether the field is still held by the local or has been repacked
    in the original input. Other outputs can receive the resident once. -/
def packedState (root field dst : Nat) (fields : List Nat) (resident restored : Bool) : Option (Bool × Bool) :=
  if dst == field || fields.contains root then none
  else if dst == root then
    if resident && fields == [field] then some (false,true) else none
  else if fields.contains field then
    if resident && fields.count field == 1 then some (false,restored) else none
  else some (resident,restored)

/-- A normal publication suffix can jump, construct records and return.
    The caller selects which packs it can observe and which exits count. -/
@[specialize] def tail (p : CheckedProc) (pack : Nat → List Nat → α → Option α)
    (finish : Bool → α → β) (reject : β) (pc : Nat) (state : α) : Nat → β
  | 0 => reject
  | budget+1 =>
    match p.code[pc]? with
    | some (.ret ok) => finish ok state
    | some (.jump dst) => tail p pack finish reject dst state budget
    | some (.step (.pack dst fields) yes _) =>
      match pack dst fields state with
      | none => reject
      | some next => tail p pack finish reject yes next budget
    | _ => reject

/-- The projected local ends vacant. Its root is restored on the exits
    that retain the original input. -/
def transferTail (p : CheckedProc) (slot : Slot) (root field pc : Nat) (resident restored : Bool) :=
  tail p (fun d fs (s : Bool × Bool) => packedState root field d fs s.1 s.2)
    (fun ok s => if !s.1 && s.2 == p.decl.liveOnExit ok slot then some ok else none)
    none pc (resident,restored)

/-- An input has one opening, a fresh result has none, and other openings
    cannot use either the root or its local. -/
def Plan.separate (plan : Plan) (opens : List Plan) (field : Nat) (input : Bool) : Bool :=
  opens.countP (·.root == plan.root) == input.toNat && opens.all (fun q => q.root == plan.root ||
    (q.root != field && !q.fields.contains plan.root && !q.fields.contains field))

end Vive.Core.RecordFields
