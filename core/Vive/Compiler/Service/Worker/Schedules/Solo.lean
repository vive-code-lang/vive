-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Verify
import Vive.C.Service.Body.Scheduling.Solo.Creation

/-!
# Worker certificates for launches that never select between two children

A solo certificate covers every launch configuration. The same profile
values and public results apply to any successful-start selector. Casting
the profile list transports the certificate without repeating execution.
-/
namespace Vive.Compiler.Service.Worker

open C.Service.Body (Definitions)
open C.Service.Body.Scheduling (Granularity State soloAt session solo_walk)
variable {c : Product p trusted opts} {model : Backend} {g : Granularity}

def orderAt (g : Granularity) (ticks : Nat → Nat) : Engine State := fun defs => session defs ticks g

def order (ticks : Nat → Nat) : Engine State := orderAt .label ticks

def startingAt (g : Granularity) (pick : Nat → Nat × Bool) : Engine State :=
  fun defs => C.Service.Body.Scheduling.driver defs pick g

theorem solo_creates (ok : target (soloAt g defs) main cfg n = .ok out) (pick : Nat → Nat × Bool) :
    target (startingAt g pick defs) main cfg n = .ok out := by
  unfold target at ok
  cases hit : (soloAt g defs).walk cfg 0 n ((soloAt g defs).start main.input) with
  | none => simp [hit,publish] at ok
  | some s =>
    rw [hit] at ok
    obtain ⟨z,path,equal⟩ := C.Service.Body.Scheduling.Solo.result_eq (pick := pick) hit
    let d := startingAt g pick defs
    have steps : d.walk cfg 0 n (d.start main.input) = some z := path
    have view : d.result main.input.slots.length z = (soloAt g defs).result main.input.slots.length s :=
      (equal _).symm
    change publish main d (d.walk cfg 0 n (d.start main.input)) = _
    simpa only [steps,publish,view] using ok

theorem Certificate.varies (checked : Certificate c (soloAt g) model) (ticks : Nat → Nat × Bool) (cfg) :
    target (startingAt g ticks model.defs) checked.body cfg fuel = target (soloAt g model.defs) checked.body cfg fuel := by
  obtain ⟨_,_,same⟩ := checked.agrees cfg
  exact (solo_creates same ticks).trans same.symm

def Certificate.starting (checked : Certificate c (soloAt g) model) (ticks : Nat → Nat × Bool) : Certificate c (startingAt g ticks) model := by
  let test := fun e : Engine State => fun cfg => (source c.graph cfg model.observe,target (e model.defs) checked.body cfg fuel)
  have eq : test (startingAt g ticks) = test (soloAt g) :=
    funext (fun cfg => congrArg (source c.graph cfg model.observe, ·) (checked.varies ticks cfg))
  refine ⟨checked.toImage,?_,?_⟩
  · change Launch.Profiles {} (test (startingAt g ticks)) []
    rw [eq]
    exact checked.launches
  · change ∀ cfg, Equal (test (startingAt g ticks) cfg)
    rw [eq]
    exact checked.agrees

theorem solo_target (ok : target (soloAt g defs) main cfg n = .ok out) (ticks : Nat → Nat) :
    target (orderAt g ticks defs) main cfg n = .ok out :=
  solo_creates ok (fun i => (ticks i,true))

theorem Certificate.only (checked : Certificate c (soloAt g) model) (ticks : Nat → Nat) (cfg) :
    target (orderAt g ticks model.defs) checked.body cfg fuel = target (soloAt g model.defs) checked.body cfg fuel :=
  checked.varies (fun i => (ticks i,true)) cfg

def Certificate.solo_order (checked : Certificate c (soloAt g) model) (ticks : Nat → Nat) : Certificate c (orderAt g ticks) model :=
  checked.starting (fun i => (ticks i,true))

/-- All prefixes strictly within the tested budget execute alone, including
    prefixes of services that are still pending at that budget. -/
theorem Certificate.alone (checked : Certificate c (soloAt g) model) (cfg)
    (ticks : Nat → Nat) (before : k < fuel) :
    let d := orderAt g ticks model.defs
    ∃ x, d.walk cfg 0 k (d.start checked.body.input) = some x ∧ x.1.Alone := by
  obtain ⟨_,_,ok⟩ := checked.agrees cfg
  let solo := soloAt g model.defs
  change target solo checked.body cfg fuel = .ok _ at ok
  cases hit : solo.walk cfg 0 fuel (solo.start checked.body.input)
  · simp only [target,hit,publish] at ok
    cases ok
  · exact C.Service.Body.Scheduling.solo_prefix hit before ticks

theorem Certificate.always_alone (checked : Certificate c (soloAt g) model)
    (source_ : source c.graph cfg model.observe = .ok (some answer)) (ticks : Nat → Nat) (k : Nat) :
    let d := orderAt g ticks model.defs
    ∃ x, d.walk cfg 0 k (d.start checked.body.input) = some x ∧ x.1.Alone := by
  obtain ⟨_,ref,out⟩ := checked.agrees cfg
  have got : target (soloAt g model.defs) checked.body cfg fuel = .ok (some answer) := out.trans (ref.symm.trans source_)
  obtain ⟨w,done,_⟩ := received got
  exact C.Service.Body.Scheduling.solo_completed done ticks k

end Vive.Compiler.Service.Worker
