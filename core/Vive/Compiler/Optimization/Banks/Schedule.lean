-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Active
import Vive.Compiler.Optimization.Banks.Rejoin

/-! Lift the paired frame step through the actual scheduling tree.
All ticks agree in a graph with a fork, so both runs select the same
child at every depth. In a single task a save and pop can share a tick. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
variable {env : Methods} {policy : RunPolicy} {p q : Checked} {cfg : Runtime.Service.RunOptions}

private abbrev Paired (env : Methods) (policy : RunPolicy) (base : Option String) (x y : Result (Task × World)) :=
  Couple env policy base x.toOption y.toOption

private theorem wrap (pair : Paired env policy small x y) (left right : Task → Task)
    (run : ∀ {a b}, Tree env policy small a b → Tree env policy base (left a) (right b)) :
    Paired env policy base (do let (a,u) ← x; return (left a,u)) (do let (b,v) ← y; return (right b,v)) := by
  cases x <;> cases y
  · exact .error
  · cases pair
  · cases pair
  · cases pair with | tree h => exact .tree (run h)

private theorem arrive (same : Siblings env original arms) (first : Fulfilled env (some arms.left.name) l ls)
    (second : Fulfilled env (some arms.right.name) r rs) : original.continuation l r = arms.continuation l r :=
  same.2.2 _ _ (first _ rfl).2 (second _ rfl).2

theorem Tree.steady (fixed : env.fixed = true) (linked : Linked p q env) (tree : Tree env policy base source target) :
    Couple env policy base (tick p cfg policy i (some (source,w))) (tick q cfg policy i (some (target,w))) := by
  change Paired env policy base (visit (Scheduler.active p cfg policy) i w source) (visit (Scheduler.active q cfg policy) i w target)
  induction tree generalizing i with
  | next path live =>
    rcases path.go (i := i) (j := i) (cfg := cfg) (w := w) linked live with one|two
    · exact one
    · cases fixed.symm.trans two.1
  | done same quiet => exact .tree (.done same quiet)
  | @fork base _ a b pc full slots ls rs arms original l l' r r' held cut _ path prior site binds same left right il ir =>
    have updateL := wrap (il (i := i/2))
      (fun x => .joining (parked a pc slots held ls arms) original cut x r)
      (fun x => .joining (parked b pc slots held rs arms) arms cut x r')
      (fun changed => .fork fixed path prior site binds same changed right)
    have updateR := wrap (ir (i := i/2))
      (fun y => .joining (parked a pc slots held ls arms) original cut l y)
      (fun y => .joining (parked b pc slots held rs arms) arms cut l' y)
      (fun changed => .fork fixed path prior site binds same left changed)
    rw [Scheduler.visit.eq_def,Scheduler.visit.eq_def]
    cases left <;> cases right <;> dsimp only
    case done.done =>
      cases rejoin cut _ _ with
      | error => exact .error
      | ok =>
        rw [same.1.2,same.2.1.2,arrive same (by assumption) (by assumption)]
        apply Couple.tree
        refine Tree.next path (prior.rejoin fixed site binds ?_ ?_ ?_ ?_) <;> assumption
    all_goals first | exact updateL | exact updateR | split <;> assumption

open Interleaving.Schedule in
theorem Tree.runTogether (fixed : env.fixed = true) (linked : Linked p q env) (tree : Tree env policy base a b)
    (ticks : List Nat) : Couple env policy base (run p cfg policy a w ticks).toOption (run q cfg policy b w ticks).toOption := by
  induction ticks generalizing a b w with
  | nil => exact .tree tree
  | cons i ticks ih =>
    have pair := tree.steady (i := i) (cfg := cfg) (w := w) fixed linked
    change Paired env policy base (Scheduler.step p cfg policy i w a) (Scheduler.step q cfg policy i w b) at pair
    rw [run,run]
    generalize Scheduler.step p cfg policy i w a = x at pair ⊢
    generalize Scheduler.step q cfg policy i w b = y at pair ⊢
    cases x <;> cases y
    · exact .error
    · cases pair
    · cases pair
    · cases pair with | tree t => exact ih t

theorem tracks (linked : Linked p q env) : Tracks p q cfg policy (Whole env policy) := by
  rintro i j s t ⟨clock,rel⟩
  by_cases fix : env.fixed = true
  · cases clock fix
    left
    refine ⟨fun _ => rfl,?_⟩
    cases rel with
    | error => exact .error
    | tree h => exact h.steady fix linked
  cases rel with
  | error => left; exact ⟨fun h => (fix h).elim,.error⟩
  | tree h =>
    cases h with
    | done eq paid => left; exact ⟨fun h => (fix h).elim,.tree (.done eq paid)⟩
    | next path live =>
      rcases path.go (i := i) (j := j) linked live with one|two
      · left; exact ⟨fun h => (fix h).elim,one⟩
      · right; exact ⟨fun h => (fix h).elim,two.2⟩
    | fork impossible => contradiction

end Vive.Compiler.Optimization.Banks
