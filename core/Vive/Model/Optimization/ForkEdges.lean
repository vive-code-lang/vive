import Vive.Std.Rules

namespace Vive.Model.Optimization.ForkEdges


open Language
open Standard (Op Cut)

/-- Both children run. An immediate failure determines the join even when
    the other child's result and effects are unknown. -/
private def joined? : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Keep the cut and both children so the original fork still performs their
    effects. Only a change to the continuation needs another reachability pass. -/
def rewrite? (entryReturns : Array (Option Bool)) : Instr Op Cut → Option (Instr Op Cut)
  | .fork cut l r yes no =>
    if yes == no then none else
      (joined? (entryReturns[l]?).join (entryReturns[r]?).join).map fun result =>
        let target := pick (yes, no) result
        .fork cut l r target target
  | _ => none

private theorem joined_correct {left right : Option Bool} {bl br reported : Bool}
    (hl : left.all (· == bl)) (hr : right.all (· == br))
    (chosen : joined? left right = some reported) : reported = (bl && br) := by
  rcases left with _ | (_ | _) <;> rcases right with _ | (_ | _) <;>
    cases bl <;> cases br <;> simp_all [joined?]

/-- For all child outcomes consistent with their immediate returns, the two
    fork instructions run the same children and join at the same PC. -/
theorem rewrite_correct {entryReturns : Array (Option Bool)} {bl br : Bool}
    (hl : (entryReturns[l]?).join.all (· == bl)) (hr : (entryReturns[r]?).join.all (· == br))
    (changed : rewrite? entryReturns (.fork cut l r yes no) = some out) :
    out = .fork cut l r (pick (yes,no) (bl && br)) (pick (yes,no) (bl && br)) := by
  simp only [rewrite?] at changed
  split at changed
  · contradiction
  · obtain ⟨result, known, rfl⟩ := Option.map_eq_some'.mp changed
    rw [joined_correct hl hr known]

end Vive.Model.Optimization.ForkEdges
