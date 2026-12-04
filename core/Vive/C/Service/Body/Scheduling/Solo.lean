-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Routing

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

def session (defs : Definitions) (ticks : Nat → Nat) (g : Granularity := .label) :=
  driver defs (fun i => (ticks i,true)) g

theorem seeded (defs : Definitions) (ticks : Nat → Nat) (g : Granularity) (cfg i k s) :
    (session defs ticks g).walk cfg i k s = (session defs ticks).walk cfg i k s := by
  induction k generalizing i s with
  | zero => rfl
  | succ k ih =>
    cases s with
    | none => rfl
    | some x =>
      have eq : (session defs ticks g).next i x = (session defs ticks).next i x := rfl
      simp only [Driver.walk,eq]
      split <;> first | rfl | exact ih _ _

def solo (defs : Definitions) : Driver State where
  start := (stock defs).start
  next i s :=
    match s.1 with
    | .joined .. => some (.fixed none)
    | _ => (stock defs).next i s
  result := result
  terminal := by
    intro count state
    rcases state with ⟨task,w⟩
    cases task <;> simp [result,stock,driver,Task.stopped]

private theorem next (s : State) : (solo defs).next i s = (session defs ticks).next i s ∨
    (solo defs).next i s = some (.fixed none) := by
  rcases s with ⟨task,w⟩
  cases task <;> first | exact .inl rfl | exact .inr rfl

private theorem nil (d : Driver α) : d.walk cfg i k none = none := by cases k <;> rfl

theorem solo_walk (seen : (solo defs).walk cfg i n s = some t) (ticks : Nat → Nat) :
    (session defs ticks).walk cfg i n s = some t := by
  induction n generalizing s i with
  | zero => exact seen
  | succ n ih =>
    cases s with
    | none => cases seen
    | some x =>
      rcases next (defs := defs) (i := i) (ticks := ticks) x with same | bad
      · simp only [Driver.walk,same] at seen
        simp only [Driver.walk]
        cases hit : (session defs ticks).next i x <;> simp only [hit] at seen
        · exact seen
        · exact ih seen
      · simp only [Driver.walk,bad,Effect.run,nil] at seen
        cases seen

theorem solo_worker (seen : (solo defs).worker cfg input n = some w) (ticks : Nat → Nat) :
    (session defs ticks).worker cfg input n = some w := by
  obtain ⟨s,ran,out⟩ := Option.bind_eq_some.mp seen
  unfold Driver.worker
  change ((session defs ticks).walk cfg 0 n ((solo defs).start input)).bind _ = _
  rw [solo_walk ran ticks]
  exact out

end Vive.C.Service.Body.Scheduling
