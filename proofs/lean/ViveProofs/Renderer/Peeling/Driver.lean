-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Simulation

/-! A common proof interface to the two deterministic C interpreters.
    A closed invocation has no external service. The open interpreter
    supplies a response and the corresponding host state. -/
namespace ViveProofs.Renderer.Peeling.Driver
open Vive.C.Scalar
open Foreign (Service BlockEffect)

abbrev Handler (σ : Type) := Option (Service σ)
abbrev Config (σ : Type) := Program.State × σ
variable (service : Handler σ)

private def ordinary : BlockEffect → Program.State
  | .pure v => v
  | .query _ => .undefined

private theorem normal (w : Worker) :
    ordinary (Foreign.effect xs w cur stack) = Program.step xs w cur stack := by
  unfold Foreign.effect
  cases Program.step xs w cur stack with
  | running | returned => rfl
  | undefined => simp only []; cases Foreign.offer xs w cur stack <;> rfl

def enact (a : BlockEffect) (s : σ) :=
  match service with
  | none => (ordinary a,s)
  | some handler => a.run handler s

def run (xs : List String) (fuel : Nat) (init : Config σ) :=
  match service with
  | none => (Program.run xs fuel init.1,init.2)
  | some provider => Foreign.run xs provider fuel init

theorem zero (init : Config σ) : run service xs 0 init = init := by cases service <;> rfl

theorem done (n : Nat) : run service xs n (.returned ok s,t) = (.returned ok s,t) := by
  cases service <;> cases n <;> rfl

theorem stuck (n : Nat) : run service xs n (.undefined,t) = (.undefined,t) := by
  cases service <;> cases n <;> rfl

theorem next (w : Worker) :
    run service xs (n+1) (.running w cur stack,t) =
      run service xs n (enact service (Foreign.effect xs w cur stack) t) := by
  cases service with
  | none => simp [run,enact,normal,Program.run]
  | some => rfl

theorem append (xs : List String) (n k : Nat) (s : Config σ) :
    run service xs (n+k) s = run service xs k (run service xs n s) := by
  induction n generalizing s with
  | zero => simp only [Nat.zero_add,zero]
  | succ n ih =>
    obtain ⟨state,t⟩ := s
    cases state with
    | returned => rw [done,done,done]
    | undefined => rw [stuck,stuck,stuck]
    | running => rw [Nat.succ_add,next,ih,next]

theorem remains {n m : Nat} (le : n ≤ m) (hit : run service xs n s = (.returned ok dest,t)) :
    run service xs m s = (.returned ok dest,t) := by
  rw [show m = n+(m-n) by omega,append,hit,done]

theorem initial (s : Config σ) (checked : Typed s.1) : Typed (run service xs n s).1 := by
  cases service with
  | none => exact Peeling.run checked
  | some _ => exact replay checked

abbrev Together (h c : Config σ) := Related h.1 c.1 ∧ h.2 = c.2

private theorem agree (m : Joint x y) : Together (enact service x t) (enact service y t) := by
  cases m with
  | pure paired => cases service <;> exact ⟨paired,rfl⟩
  | query name args after_ =>
    cases service with
    | none => exact ⟨.undefined,rfl⟩
    | some provider =>
      simp only [enact,BlockEffect.run,name,args]
      exact ⟨after_ _,rfl⟩

private theorem ordinary_ : enact service (.pure x) t = (x,t) := by cases service <;> rfl

theorem takes (m : Macro ys x y) (t : σ) :
    Together (enact service x t) (enact service y t) ∨ Together (enact service x t) (run service ys 1 (enact service y t)) := by
  cases m with
  | once one => exact .inl (agree service one)
  | twice second =>
    right
    rw [ordinary_,next,zero]
    exact agree service second

end ViveProofs.Renderer.Peeling.Driver
