import Vive.Model.Optimization.ForkEdges
import Vive.Model.Optimization.ScratchReach

/-! Composition and closure of rewrites on the modeled scheduler. -/
namespace Vive.Model.Optimization

open Vive.Analysis

open Language

private def fixedEdge (saved : SavedSlots.Plan) (entryReturns : Array (Option Bool)) (id : Nat)
    (stmt : Constants.Statement) : Option Constants.Statement :=
  (Scratch.emptyRestore saved id stmt).orElse fun _ => ForkEdges.rewrite? entryReturns stmt

private def changes (saved : SavedSlots.Plan) (entryReturns : Array (Option Bool))
    (proc : Reach.Procedure) : Bool :=
  proc.code.any fun s => s.any fun op => (fixedEdge saved entryReturns proc.id op).isSome

private def rewrite (saved : SavedSlots.Plan) (entryReturns : Array (Option Bool))
    (proc : Reach.Procedure) : Reach.Procedure :=
  if changes saved entryReturns proc then
    let code := proc.code.map fun s => s.map fun op => (fixedEdge saved entryReturns proc.id op).getD op
    {proc with code := Reach.prune code}
  else proc

private def sweep (size entry : Nat) (entryReturns : Array (Option Bool)) :
    Nat → List Reach.Procedure → Except String (List Reach.Procedure × SavedSlots.Plan)
  | 0, kept => .ok (kept, Scratch.analyze kept)
  | fuel + 1, kept =>
    let saved := Scratch.analyze kept
    if kept.any (changes saved entryReturns) then do
      let next ← Reach.refine size entry kept (rewrite saved entryReturns)
      sweep size entry entryReturns fuel next
    else .ok (kept, saved)

/-- A removed edge can disconnect the last save to a different bank. Compute
    each scratch plan on the whole retained graph before rewriting any edges.
    Each nonterminal round removes a restore or fixes a fork's continuations.
    Neither transformation introduces an instruction at a new PC. -/
def plan (program : Program Standard.Ctx Standard.Op Standard.Cut) (entry : Nat)
    (entryReturns : Array (Option Bool)) : Except String (List Reach.Procedure × SavedSlots.Plan) := do
  let kept ← Reach.plan program entry
  let kept := (ScratchReach.entry? entry kept).elim kept fun proc => [proc]
  let fuel := kept.foldl (fun n proc => n + proc.code.size) 0
  sweep program.length entry entryReturns fuel kept

private abbrev Defines (entry : Nat) (kept : List Reach.Procedure) : Prop :=
  entry ∈ kept.map Reach.Procedure.id ∧
  ∀ p ∈ kept, ∀ id ∈ p.targets, id ∈ kept.map Reach.Procedure.id

private theorem sweep_closed (initial : Defines entry before)
    (finished : sweep size entry entryReturns fuel before = .ok (kept, saved)) : Defines entry kept := by
  induction fuel generalizing before with
  | zero => cases finished; exact initial
  | succ fuel ih =>
    simp only [sweep] at finished
    split at finished
    · cases result : Reach.refine size entry before (rewrite (Scratch.analyze before) entryReturns) with
      | error => rw [result] at finished; contradiction
      | ok next =>
        rw [result] at finished
        exact ih (Reach.refine_closed result) finished
    · cases finished; exact initial

/-- The modeled procedure graph contains the entry and every procedure referenced
    by a retained call, tail or fork, including after any number of edge rewrites. -/
theorem plan_closed {program entry entryReturns kept saved}
    (finished : plan program entry entryReturns = .ok (kept, saved)) :
    entry ∈ kept.map Reach.Procedure.id ∧
    ∀ p ∈ kept, ∀ id ∈ p.targets, id ∈ kept.map Reach.Procedure.id := by
  unfold plan at finished
  cases first : Reach.plan program entry with
  | error => rw [first] at finished; contradiction
  | ok before =>
    rw [first] at finished
    change sweep program.length entry entryReturns _
      ((ScratchReach.entry? entry before).elim before fun p => [p]) = .ok (kept, saved) at finished
    cases fast : ScratchReach.entry? entry before with
    | none =>
      rw [fast] at finished
      exact sweep_closed (Reach.plan_closed first) finished
    | some p =>
      rw [fast] at finished
      apply sweep_closed (before := [p]) ?_ finished
      obtain ⟨root, leaf⟩ := ScratchReach.entry?_shape fast
      refine ⟨by simp [root], ?_⟩
      intro proc member id target
      obtain rfl := List.mem_singleton.mp member
      simp [leaf] at target

end Vive.Model.Optimization
