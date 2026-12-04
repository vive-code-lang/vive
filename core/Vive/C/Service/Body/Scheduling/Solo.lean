-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Creation
import Vive.C.Service.Body.Scheduling.Separation

/-!
# Executions needing no choice between workers

The solo driver follows the stock labels up to the first turn at
a joined parent. A successful prefix of the solo driver therefore
describes the exact state reached under every sequence of selectors
with successful thread creation.
-/
namespace Vive.C.Service.Body.Scheduling

open Vive.C.Service.Banks (Pair)
open Vive.C.Service.Banks.Calling (Start)

def session (defs : Definitions) (ticks : Nat → Nat) (g : Granularity := .label) (how : Starts := true) :=
  driver defs (fun i => how.select (ticks i)) g

theorem seeded (defs : Definitions) (ticks : Nat → Nat) (g : Granularity) (cfg i k s) {how : Starts} :
    (session defs ticks g how).walk cfg i k s = (session defs ticks .label how).walk cfg i k s := by
  induction k generalizing i s with
  | zero => rfl
  | succ k ih =>
    cases s with
    | none => rfl
    | some x =>
      have eq : (session defs ticks g how).next i x = (session defs ticks .label how).next i x := rfl
      simp only [Driver.walk,eq]
      split <;> first | rfl | exact ih _ _

def soloAt (g : Granularity) (defs : Definitions) : Driver State where
  start := (session defs id g).start
  next i s :=
    match s.1 with
    | .joined .. => some (.fixed none)
    | _ => (stock defs).next i s
  result := result
  terminal := by
    intro count state
    rcases state with ⟨task,w⟩
    cases task <;> simp [result,stock,driver,Task.stopped]

def solo := soloAt .label

private theorem next (s : State) : (soloAt g defs).next i s = (session defs ticks g).next i s ∨
    (soloAt g defs).next i s = some (.fixed none) := by
  rcases s with ⟨task,w⟩
  cases task <;> first | exact .inl rfl | exact .inr rfl

private theorem nil (d : Driver α) : d.walk cfg i k none = none := by cases k <;> rfl

theorem solo_walk (seen : (soloAt g defs).walk cfg i n s = some t) (ticks : Nat → Nat) :
    (session defs ticks g).walk cfg i n s = some t := by
  induction n generalizing s i with
  | zero => exact seen
  | succ n ih =>
    cases s with
    | none => cases seen
    | some x =>
      rcases next (defs := defs) (i := i) (ticks := ticks) (g := g) x with same | bad
      · simp only [Driver.walk,same] at seen
        simp only [Driver.walk]
        cases hit : (session defs ticks g).next i x <;> simp only [hit] at seen
        · exact seen
        · exact ih seen
      · simp only [Driver.walk,bad,Effect.run,nil] at seen
        cases seen

theorem solo_worker (seen : (soloAt g defs).worker cfg input n = some w) (ticks : Nat → Nat) :
    (session defs ticks g).worker cfg input n = some w := by
  obtain ⟨s,ran,out⟩ := Option.bind_eq_some.mp seen
  unfold Driver.worker
  change ((session defs ticks g).walk cfg 0 n ((soloAt g defs).start input)).bind _ = _
  rw [solo_walk ran ticks]
  exact out

/-- No other worker has been launched into the current task. -/
def Task.Alone : Task → Prop
  | .joined .. => False
  | _ => True

theorem Task.Alone.separated (alone : Task.Alone t) : Inventory.Separated w t := by
  cases t <;> trivial

private theorem new_scope (seen : (soloAt g defs).walk cfg i (n+1) (some s) = some t) : s.1.Alone := by
  rcases s with ⟨task,w⟩
  cases task <;> try trivial
  simp only [Driver.walk,soloAt,Effect.run,nil] at seen
  cases seen

private theorem alone_prefix (seen : (soloAt g defs).walk cfg i n s = some t) (before : k < n) :
    ∃ x, (soloAt g defs).walk cfg i k s = some x ∧ x.1.Alone := by
  induction n generalizing i k s with
  | zero => omega
  | succ n ih =>
    cases s with
    | none => cases seen
    | some start =>
      have first := new_scope seen
      cases k with
      | zero => exact ⟨_,rfl,first⟩
      | succ k =>
        cases now : (soloAt g defs).next i start <;> simp only [Driver.walk,now] at seen ⊢
        · exact ⟨_,rfl,first⟩
        · exact ih seen (by omega)

theorem solo_prefix (seen : (soloAt g defs).walk cfg i n s = some t) (before : k < n) (ticks : Nat → Nat) :
    ∃ x, (session defs ticks g).walk cfg i k s = some x ∧ x.1.Alone := by
  obtain ⟨x,walk,alone⟩ := alone_prefix seen before
  exact ⟨x,solo_walk walk ticks,alone⟩

theorem solo_completed (done : (soloAt g defs).worker cfg input n = some w) (ticks : Nat → Nat) (k : Nat) :
    ∃ x, (session defs ticks g).walk cfg 0 k ((session defs ticks g).start input) = some x ∧ x.1.Alone := by
  have more := (soloAt g defs).worker_more done (show n ≤ k+n+1 by omega)
  obtain ⟨t,seen,_⟩ := Option.bind_eq_some.mp more
  exact solo_prefix seen (by omega) ticks

end Vive.C.Service.Body.Scheduling
