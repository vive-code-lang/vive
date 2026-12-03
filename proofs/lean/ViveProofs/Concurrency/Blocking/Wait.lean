-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Requests

/-! # Simultaneous waits before provider entry

    To compare a blocked scheduler state with the effect analysis,
    enter each pending leaf in the model. These silent entries touch
    separate actor cursors, preserve the resources and create no
    completed child. The final model state would be stalled. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles Execution)
open Progress (Resources)

variable {contracts : Effects.Control.Contracts}
variable {p : Checked} {cert : Control.Certificate p name contracts} {v : State}

def Before (p : Checked) (env : Handles) (resources : Resources) (who : Actor) (x : Live) (contracts : Effects.Control.Contracts := Proc.providerEffect) :=
  ∃ a, live a = x ∧ Body p a ∧ ∃ r : Hosted.Request p a, ¬Enabled env resources who r contracts

def NoJoin (v : State) :=
  ∀ who pc l r x y, v.actors.lookup who = some (.join pc) →
    v.actors.lookup (who++[true]) = some (.done l x) → v.actors.lookup (who++[false]) ≠ some (.done r y)

private def Inside (p : Checked) (env : Handles) (resources : Resources) (who : Actor) (x : Live) (contracts : Effects.Control.Contracts := Proc.providerEffect) :=
  ∀ v : State, v.resources = resources → ∃ c, Control.Blocked p env v who x c contracts

private def Waiting (p : Checked) (env : Handles) (v : State) (remaining : List Actor) (contracts : Effects.Control.Contracts := Proc.providerEffect) :=
  ∀ i x, v.actors.lookup i = some (.run x) →
    Inside p env v.resources i x contracts ∨ (i ∈ remaining ∧ Before p env v.resources i x contracts)

theorem unfinished (pick : v.actors.lookup i = some c) (live_ : ∀ ok x, c ≠ .done ok x) : ¬Progress.complete v := by
  intro done
  unfold Progress.complete at done
  split at done
  · rename_i ok x eq
    rw [eq,Actors.lookup_cons] at pick
    split at pick
    · exact live_ _ _ (Option.some.inj pick).symm
    · contradiction
  · contradiction

private theorem NoJoin.update (h : NoJoin v) (here : v.actors.lookup key = some cur) :
    NoJoin (Progress.update v key (.run next)) := by
  intro i parent l r x y at_ left right
  rw [Actors.update here] at at_ left right
  split at at_
  · cases Option.some.inj at_
  split at left
  · cases Option.some.inj left
  split at right
  · cases Option.some.inj right
  exact h _ _ _ _ _ _ at_ left right

private theorem Waiting.reduce (all : Waiting p env v (i::rest) contracts)
    (skip : ¬∃ x, v.actors.lookup i = some (.run x) ∧ Before p env v.resources i x contracts) : Waiting p env v rest contracts := by
  intro id x hit
  rcases all id x hit with yes | ⟨mem,before⟩
  · exact .inl yes
  rcases List.mem_cons.mp mem with rfl | later
  · exact (skip ⟨x,hit,before⟩).elim
  · exact .inr ⟨later,before⟩

private theorem Waiting.enter (all : Waiting p env v (i::rest) contracts) (here : v.actors.lookup i = some old)
    (blocked : Inside p env v.resources i next contracts) : Waiting p env (Progress.update v i (.run next)) rest contracts := by
  intro key x hit
  rw [Actors.update here] at hit
  split at hit
  · rename_i same
    cases same
    cases hit
    exact .inl blocked
  · rename_i ne
    rcases all key x hit with yes | ⟨mem,before⟩
    · exact .inl yes
    · exact .inr ⟨(List.mem_cons.mp mem).resolve_left ne,before⟩

private theorem normalize (all : Waiting p env v pending contracts) (run : Execution cert env w v)
    (joins : NoJoin v) (notDone : ¬Progress.complete v) : False := by
  induction pending generalizing w v with
  | nil =>
    apply notDone
    apply run.no_deadlock
    refine ⟨?_,joins⟩
    intro who a pick
    rcases all who a pick with entered | ⟨mem,_⟩
    · exact entered v rfl
    · contradiction
  | cons i rest ih =>
    by_cases waiting : ∃ x, v.actors.lookup i = some (.run x) ∧ Before p env v.resources i x contracts
    · obtain ⟨_,hit,a,rfl,code,call,off⟩ := waiting
      obtain ⟨_,next⟩ := enter run hit code call
      have active := Actors.updated hit (.run (entered call))
      obtain ⟨c,contract⟩ := promised call next active
      have held : Inside p env v.resources i (entered call) contracts := by
        intro world eq
        exact ⟨c,unavailable call code contract (by rwa [eq])⟩
      exact ih (all.enter hit held) next (joins.update hit) (unfinished active (by intro _ _ bad; cases bad))
    · exact ih (all.reduce waiting) run joins notDone

/-- A reachable model execution cannot have an unavailable call
    at every runnable cursor and no eligible join. -/
theorem no_waiting (run : Execution cert env w v) (joins : NoJoin v) (notDone : ¬Progress.complete v) :
    ¬(∀ i x, v.actors.lookup i = some (.run x) → Before p env v.resources i x contracts) := by
  intro wait
  refine normalize (pending := v.actors.map Prod.fst) ?_ run joins notDone
  intro i x hit
  have cur := wait i x hit
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  exact .inr ⟨by simp [eq],cur⟩

end ViveProofs.Concurrency.Blocking
