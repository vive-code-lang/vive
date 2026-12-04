-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Verify
import Vive.C.Service.Body.Scheduling.Solo

/-!
# Worker certificates for launches that never select between two children

A solo certificate covers every launch configuration. The same profile
values and public results apply to any successful-start selector. Casting
the profile list transports the certificate without repeating execution.
-/
namespace Vive.Compiler.Service.Worker

open C.Service.Body (Definitions)
open C.Service.Body.Scheduling (Granularity State solo session solo_walk)
variable {c : Product p trusted opts} {model : Backend}

def orderAt (g : Granularity) (ticks : Nat → Nat) : Engine State := fun defs => session defs ticks g

def order (ticks : Nat → Nat) : Engine State := orderAt .label ticks

theorem solo_target (ok : target (solo defs) main cfg n = .ok out) (ticks : Nat → Nat) :
    target (order ticks defs) main cfg n = .ok out := by
  unfold target at ok
  cases hit : (solo defs).walk cfg 0 n ((solo defs).start main.input) with
  | none => simp [hit,publish] at ok
  | some s =>
    rw [hit] at ok
    change publish main _ ((session defs ticks).walk cfg 0 n ((solo defs).start main.input)) = _
    rw [solo_walk hit ticks]
    exact ok

theorem Certificate.only (checked : Certificate c solo model) (ticks : Nat → Nat) (cfg) :
    target (order ticks model.defs) checked.body cfg fuel = target (solo model.defs) checked.body cfg fuel := by
  obtain ⟨_,_,same⟩ := checked.agrees cfg
  exact (solo_target same ticks).trans same.symm

def Certificate.solo_order (checked : Certificate c solo model) (ticks : Nat → Nat) : Certificate c (order ticks) model := by
  let test := fun e : Engine State => fun cfg => (source c.graph cfg model.observe,target (e model.defs) checked.body cfg fuel)
  have eq : test (order ticks) = test solo :=
    funext (fun cfg => congrArg (source c.graph cfg model.observe, ·) (checked.only ticks cfg))
  refine ⟨checked.toImage,?_,?_⟩
  · change Launch.Profiles {} (test (order ticks)) []
    rw [eq]
    exact checked.launches
  · change ∀ cfg, Equal (test (order ticks) cfg)
    rw [eq]
    exact checked.agrees

end Vive.Compiler.Service.Worker
