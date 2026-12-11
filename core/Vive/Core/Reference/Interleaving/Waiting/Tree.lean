-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Turns

/-! Checking whether every choice blocks takes one traversal of the
    pending joins. A completed subtree needs no further tick. -/
namespace Vive.Core.Reference.Interleaving.Waiting
open Scheduler (Task)
open Authority (Store)
open Runtime.Service (RunOptions)

inductive Branch where
  | finish | left | right | both

def branches (l r : Task) : Branch :=
  match l,r with
  | .returned (.fault _) .., _ | _, .returned (.fault _) ..
  | .returned (.returned ..) .., .returned (.returned ..) .. => .finish
  | _,_ => match l,r with
    | .returned .., _ => .right
    | _, .returned .. => .left
    | _,_ => .both

@[macro_inline] def Branch.stalled (l r : Bool) : Branch → Bool
  | .finish => false
  | .left => l
  | .right => r
  | .both => l && r

private def Branch.pick (tick : Nat) (l r : Bool) : Branch → Bool
  | .finish => false
  | .left => l
  | .right => r
  | .both => if tick%2 == 0 then l else r

private theorem picked : blocked cfg g (.joining a site cut l r) tick =
    (branches l r).pick tick (blocked cfg g l (tick/2)) (blocked cfg g r (tick/2)) := by
  cases l
  case' returned stop held banks => cases stop
  all_goals
    cases r
    case' returned s held banks => cases s
  all_goals first
    | rfl
    | by_cases even : tick%2 == 0 <;> simp [blocked,Authority.selected,branches,Branch.pick,even]

/-- Every selectable turn reaches an activation satisfying the test.
    A propagating fault or ready join is a turn of its own. -/
@[specialize] def allSelectable (test : Scheduler.Activation → Bool) : Task → Bool
  | .active a => test a
  | .returned .. => false
  | .joining _ _ _ l r => (branches l r).stalled (allSelectable test l) (allSelectable test r)

def stalled (cfg : RunOptions) (g : Store) :=
  allSelectable fun a => blocks g (Authority.action cfg a)

theorem allSelectable_visit {advance : Scheduler.Activation → σ → Result (Task × σ)} {test : Scheduler.Activation → Bool}
    (stays : ∀ a, test a → advance a host = .ok (.active a,host))
    (wait : allSelectable test task) : Scheduler.visit advance tick host task = .ok (task,host) := by
  induction task generalizing tick with
  | active a => exact stays a wait
  | returned => contradiction
  | joining a site cut l r il ir =>
    rw [allSelectable] at wait
    unfold branches at wait
    rw [Scheduler.visit.eq_def]
    dsimp only at wait ⊢
    split at wait <;> try contradiction
    split at wait
    all_goals simp_all [Branch.stalled,bind,Except.bind,pure,Except.pure]

private theorem agreement {f h : Nat → Bool} (b : Branch) (left : l = true ↔ ∀ tick : Nat, f tick = true)
    (right : r = true ↔ ∀ tick : Nat, h tick = true) :
    b.stalled l r = true ↔ ∀ tick, b.pick tick (f (tick/2)) (h (tick/2)) = true := by
  have even (tick : Nat) : (2*tick) % 2 = 0 ∧ 2*tick/2 = tick := by omega
  have odd (tick : Nat) : (2*tick+1) % 2 = 1 ∧ (2*tick+1)/2 = tick := by omega
  cases b <;> simp only [Branch.stalled,Branch.pick]
  · exact ⟨fun bad => by contradiction,fun all => all 0⟩
  · rw [left]
    exact ⟨fun all _ => all _,fun all k => by simpa only [(even k).2] using all (2*k)⟩
  · rw [right]
    exact ⟨fun all _ => all _,fun all k => by simpa only [(odd k).2] using all (2*k+1)⟩
  · rw [Bool.and_eq_true,left,right]
    constructor
    · rintro ⟨fl,hr⟩ tick
      split <;> first | apply fl | apply hr
    · intro all
      exact ⟨fun k => by simpa [(even k).1,(even k).2] using all (2*k),
        fun k => by simpa [(odd k).1,(odd k).2] using all (2*k+1)⟩

theorem stalled_iff (t : Task) : stalled cfg g t = true ↔ Deadlocked cfg g t := by
  induction t with
  | active | returned => exact ⟨fun h _ => h,fun all => all 0⟩
  | joining _ _ _ l r il ir =>
    unfold Deadlocked
    simp only [picked,stalled,allSelectable]
    exact agreement _ il ir

instance (cfg g t) : Decidable (Deadlocked cfg g t) :=
  decidable_of_iff _ (stalled_iff t)

/-- A concrete candidate prefix either fails to exhibit deadlock, or
    yields a reachable state carrying an exact proof of deadlock. -/
def exhibit (p : Checked) (cfg : RunOptions) (policy : RunPolicy)
    (task : Task) (world : Scheduler.World) (ticks : List Nat) :
    Result {state // Schedule.run p cfg policy task world ticks = .ok state ∧ Deadlocked cfg state.2.protocols state.1} :=
  match Schedule.run p cfg policy task world ticks with
  | .error why => .error why
  | .ok state =>
    if stuck : Deadlocked cfg state.2.protocols state.1 then .ok ⟨state,rfl,stuck⟩
    else .error "the reached state has a nonwaiting turn"

end Vive.Core.Reference.Interleaving.Waiting
