-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Step

/-!
# Running a mixed worker for a finite number of steps

`Steps` witnesses actual Core transitions with their producing
instructions and feasible successors. An `Agreement` identifies
the whole prefix up to the consumed fuel or return. Both its live
slot values and the control label agree with the C execution.
A return produces a permitted reference completion and, under the
deterministic profile, the exact result of the reference interpreter.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar (Status Store)
open Vive.C.Floating (Worker Platform)
open FloatingC.Flow (Image Issued)
open Arithmetic (AtPhysicalFrame)
open Arithmetic.Floating (Prediction Completion successor reachable_floating)
open Arithmetic.Floating.Sequence (Choose)

/-- A finite prefix of local moves and call-stack transitions. The reference
    choice determines exact execution at every intermediate fuel. -/
inductive Trail (p : Checked) (policy : RunPolicy) (choose : Choose) (m : Memory) :
    Nat → Machine.Frame → List Machine.Continuation → Machine.Frame → List Machine.Continuation → Prop where
  | start : Trail p policy choose m 0 f stack f stack
  | more (step : Move p policy choose m f g stack mid) (tail : Trail p policy choose m n g mid last rest) :
      Trail p policy choose m (n+1) f stack last rest

theorem Trail.prepend (path : Trail p policy choose m n f parents g stack)
    (next : Completion p policy oracle g stack m state out final result_) :
    Completion p policy oracle f parents m state out final result_ := by
  induction path with
  | start => exact next
  | more step _ ih => exact .next step.allowed (ih next)

theorem Trail.complete (path : Trail p policy choose m n f parents g []) (last : g.proc.code[g.pc]? = some (.ret ok)) :
    Completion p policy oracle f parents m state (.returned ok g.slots) m state := by
  exact path.prepend ((Arithmetic.Floating.completion_return last).mpr ⟨rfl, rfl, rfl⟩)

theorem Trail.exec (path : Trail p policy choose m n f parents g stack) (det : Deterministic choose) (extra : Nat) :
    Machine.exec p policy (extra+n) f parents m = Machine.exec p policy extra g stack m := by
  induction path with
  | start => rfl
  | more move tail ih => rw [Nat.add_succ, Machine.exec, move.canonical det]; exact ih

theorem Trail.exact (path : Trail p policy choose m n f parents g []) (det : Deterministic choose)
    (last : g.proc.code[g.pc]? = some (.ret ok)) (bound : n < fuel) :
    Machine.exec p policy fuel f parents m = .ok (.returned ok g.slots, m) := by
  rw [show fuel = (fuel - (n + 1) + 1) + n by omega, path.exec det]
  simp [Machine.exec, Machine.advance, last, bind, Except.bind, pure, Except.pure]

inductive Steps (c : Image p name symbol generated) (policy : RunPolicy) (choose : Choose) (m : Memory) :
    Nat → Nat → Slots → Nat → Slots → Prop where
  | start : Steps c policy choose m 0 i s i s
  | more (listed : i ∈ c.body.pcs) (hit : c.proc.code[i]? = some ins) (edge : j ∈ Instr.successors ins)
      (move : Move p policy choose m (frameAt c i s) (frameAt c j t))
      (rest : Steps c policy choose m n j t k u) : Steps c policy choose m (n+1) i s k u

inductive Agreement (c : Image p name symbol generated) (policy : RunPolicy) (choose : Choose) (m : Memory)
    (pc : Nat) (slots : Slots) (fuel : Nat) : Status → Prop where
  | running (trace : Steps c policy choose m fuel pc slots j tail) (here : Here c j tail store) :
      Agreement c policy choose m pc slots fuel (.running ⟨Vive.C.label j, store⟩)
  | returned (bound : k < fuel) (trace : Steps c policy choose m k pc slots j tail)
      (hit : c.proc.code[j]? = some (.ret ok)) (here : Here c j tail store) :
      Agreement c policy choose m pc slots fuel (.returned ok store)

variable {c : Image p name symbol generated} {i j n : Nat} {s t : Slots}

theorem simulate (here : Here c pc slots store) (model : Contract platform choose) (fuel : Nat) :
    Agreement c policy choose m pc slots fuel
      (c.worker.run platform c.worker.address fuel ⟨Vive.C.label pc, store⟩) := by
  induction fuel generalizing pc slots store with
  | zero => exact .running .start here
  | succ k ih =>
    have paired := step (m := m) (policy := policy) here model
    rw [Worker.run]
    generalize c.worker.step platform _ _ = state at paired ⊢
    cases paired with
    | done ret curr => exact .returned (by omega) .start ret curr
    | @next instr j next final hit edge move after =>
      have tail := ih after
      change Agreement _ _ _ _ pc slots _ (c.worker.run _ _ _ _)
      generalize c.worker.run _ _ _ _ = outcome at tail ⊢
      cases tail with
      | running trace curr => exact .running (.more here.listed hit edge move trace) curr
      | returned bound trace target curr =>
        exact .returned (Nat.succ_lt_succ bound) (.more here.listed hit edge move trace) target curr

theorem Steps.trail (path : Steps c policy choose m n i s j t) :
    Trail p policy choose m n (frameAt c i s) [] (frameAt c j t) [] := by
  induction path with
  | start => exact .start
  | more _ _ _ step _ ih => exact .more step ih

theorem Steps.complete (path : Steps c policy choose m n i s j t) (last : c.proc.code[j]? = some (.ret ok)) :
    Completion p policy oracle (frameAt c i s) [] m state (.returned ok t) m state :=
  path.trail.complete last

theorem Steps.exec (path : Steps c policy choose m n i s j t) (det : Deterministic choose) (extra : Nat) :
    Machine.exec p policy (extra+n) (frameAt c i s) [] m = Machine.exec p policy extra (frameAt c j t) [] m :=
  path.trail.exec det extra

theorem Steps.exact (path : Steps c policy choose m n i s j t) (det : Deterministic choose)
    (last : c.proc.code[j]? = some (.ret ok)) (bound : n < fuel) :
    Machine.exec p policy fuel (frameAt c i s) [] m = .ok (.returned ok t, m) :=
  path.trail.exact det last bound

/-- The terminating C prefix has a matching core execution and
    typed final physical objects. In the deterministic profile both
    interpreters reach their return within the same supplied fuel. -/
theorem Agreement.complete (pair : Agreement c policy choose m pc slots fuel (.returned ok store)) :
    ∃ j out, Here c j out store ∧ Completion p policy oracle (frameAt c pc slots) [] m state (.returned ok out) m state ∧
      (Deterministic choose → Machine.exec p policy fuel (frameAt c pc slots) [] m = .ok (.returned ok out, m)) := by
  cases pair with
  | returned bound path hit here => exact ⟨_, _, here, path.complete hit, fun d => path.exact d hit bound⟩

theorem Agreement.defined (pair : Agreement c policy choose m pc slots fuel status) : status ≠ .undefined := by
  cases pair <;> simp

end ViveProofs.Renderer.Floating.Flow
