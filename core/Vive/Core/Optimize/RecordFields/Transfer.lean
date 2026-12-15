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

/-- After the checked call, only record construction and control transfers may
    observe a projected local. Its original root is restored precisely on the
    exits that retain it. Return that exit tag along with the occupancy check. -/
def transferTail (p : CheckedProc) (slot : Slot) (root field pc : Nat) (resident restored : Bool) : Nat → Option Bool
  | 0 => none
  | fuel+1 =>
    match p.code[pc]? with
    | some (.ret ok) => if !resident && restored == p.decl.liveOnExit ok slot then some ok else none
    | some (.jump next) => transferTail p slot root field next resident restored fuel
    | some (.step (.pack dst fields) yes _) =>
      (packedState root field dst fields resident restored).bind fun state =>
        transferTail p slot root field yes state.1 state.2 fuel
    | _ => none

/-- An input has one opening, a fresh result has none, and other openings
    cannot use either the root or its local. -/
def Plan.separate (plan : Plan) (opens : List Plan) (field : Nat) (input : Bool) : Bool :=
  opens.countP (·.root == plan.root) == input.toNat && opens.all (fun q => q.root == plan.root ||
    (q.root != field && !q.fields.contains plan.root && !q.fields.contains field))

end Vive.Core.RecordFields
