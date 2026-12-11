import Vive.Analysis.Flow
import Vive.Std.Rules

namespace Vive.Model.Optimization.Reach

open Vive.Analysis

open Language
open Standard (Op Cut)

private abbrev Code := Array (Option (Instr Op Cut))

/-- Intra-procedure successors in the rewritten graph. Calls and forks can
    return to either label. Tail calls have no local successor. -/
def successors (code : Code) (pc : Nat) : List Nat :=
  match (code[pc]?).join with
  | some (.prim _ yes no) | some (.branch yes no) | some (.call _ _ yes no)
  | some (.fork _ _ _ yes no) => [yes, no]
  | some (.jump dst) => [dst]
  | some (.ret _) | some (.tail _) | none => []

private def transfer (code : Code) (pc : Nat) (_ : Unit) : List (Nat × Unit) :=
  (successors code pc).map fun dst => (dst, ())

/-- Drop PCs no longer reachable after a rewrite changes control flow. Keep
    the original table if the forward solver cannot validate its result. -/
def prune (code : Code) : Code :=
  match forward code.size () (fun _ _ => ()) (transfer code) with
  | none => code
  | some live => code.zipWith (fun stmt reached => if reached.isSome then stmt else none) live

theorem prune_on_visit {code : Code} {pc : Nat} {stmt : Instr Op Cut}
    (visit : Visit (fun src (_ : Unit) dst _ => dst ∈ successors code src) () pc ())
    (present : code[pc]? = some (some stmt)) : (prune code)[pc]? = some (some stmt) := by
  unfold prune
  cases solution : forward code.size () (fun _ _ => ()) (transfer code) with
  | none => exact present
  | some live =>
    have step {src dst} {f : Unit} (edge : dst ∈ successors code src) :
        (dst, ()) ∈ transfer code src f := List.mem_map.mpr ⟨dst, edge, rfl⟩
    obtain ⟨u, kept, _⟩ := facts_on_visit (meaning := fun (_ _ : Unit) => True)
      solution trivial (fun _ _ => trivial) (fun _ edge => ⟨(), step edge, trivial⟩) visit
    change (live[pc]?).join = some u at kept
    exact Array.getElem?_zipWith_eq_some.mpr
      ⟨some stmt, some u, present, Option.join_eq_some.mp kept, rfl⟩

end Vive.Model.Optimization.Reach
