-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Effect

/-! A driver runs a parsed worker or an interleaving of workers. The
budget counts C label visits. A completed result persists at every
larger budget. -/
namespace Vive.C.Service.Body
open Runtime.Service (RunOptions)

structure Driver (α : Type) where
  start : Inputs → Option α
  next : Nat → α → Option (Effect (Option α))
  result : Nat → α → Option Worker
  terminal : ∀ count state, (result count state).isSome → ∀ i, next i state = none

namespace Driver
variable (driver : Driver α)

def walk (cfg : RunOptions) (i : Nat) : Nat → Option α → Option α
  | n+1,some x =>
    match driver.next i x with
    | none => some x
    | some more => walk cfg (i+1) n (more.run cfg)
  | _,s => s

def worker (cfg : RunOptions) (input : Inputs) (fuel : Nat) : Option Worker :=
  (driver.walk cfg 0 fuel (driver.start input)).bind (driver.result input.slots.length)

private theorem persists (done : (driver.walk c i k s).bind (driver.result count) = some r) (more : k ≤ n) :
    (driver.walk c i n s).bind (driver.result count) = some r := by
  induction k generalizing i n s with
  | zero =>
    cases s with
    | none => cases done
    | some x =>
      have finished : driver.result count x = some r := done
      have last := driver.terminal count x (by simp [finished]) i
      cases n <;> simp [walk,last,finished]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases s with
      | none => cases done
      | some x =>
        cases go : driver.next i x <;> simp only [walk,go] at done ⊢
        · exact done
        · exact ih done (by omega)

theorem worker_more (seen : driver.worker cfg input k = some out) (more : k ≤ n) :
    driver.worker cfg input n = some out := driver.persists seen more

end Driver
end Vive.C.Service.Body
