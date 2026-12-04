-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Read
import Vive.C.Service.Body.Scheduling.Threads.Spawning
import Vive.C.Service.Body.Scheduling.Threads.Owners
import Vive.C.Service.Body.Scheduling.Threads.Generations
import Vive.Compiler.Service.Worker.Schedules.Inspect
import Vive.Compiler.Service.Worker.Verify

/-!
# Certifying the pthread lifecycle of emitted workers

Check each reached creation, capture, invocation and join.
The parent activation and its original automatic lifetimes
survive until both arms have returned.
-/
namespace Vive.Compiler.Service.Worker.Threads

open C.Service.Body.Scheduling
open Runtime.Service (RunOptions)
open C.Service.Body.Scheduling.Threads (Recorded Follows handles joined Below atPath outstanding)

structure Certificate (c : Product p trusted opts) (m : Backend := backend c.unit)
    extends Wrapper.Image c.unit c.workers m.observe where
  history : Schedules.Inspected m.defs body (C.Service.Body.Scheduling.Threads.monitor m.defs)

def certify (c : Product p trusted opts) (m : Backend := backend c.unit) : Core.Result (Certificate c m) := do
  let main ← Wrapper.read c.unit c.workers m.observe
  let some ok := Schedules.inspect m.defs main.body (C.Service.Body.Scheduling.Threads.monitor m.defs) Worker.fuel
    | throw "could not establish the pthread lifecycle and stack frame retention"
  return ⟨main,ok.down⟩

def collect (c : Product p trusted opts) (m : Backend) : Option (Certificate c m) := do
  guard (m.defs.any fun fn => fn.proc.blocks.any fun b => b.2.last matches .fork _)
  (certify c m).toOption

variable {c : Product p trusted opts} {m : Backend}

theorem Certificate.records (proof : Certificate c m) (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t, Starting.run m.defs cfg proof.body pick n = some t ∧ Recorded m.defs proof.body.input cfg pick n es t :=
  C.Service.Body.Scheduling.Threads.records (proof.history cfg).choose_spec pick n

theorem Certificate.selected (proof : Certificate c m) (reached : Starting.run m.defs cfg proof.body pick n = some s)
    (live : s.1.stopped = false) (next : (step m.defs i b s).run cfg = some z) :
    Follows m.defs s (C.Service.Body.Scheduling.Threads.mark s (i,b)) z := by
  obtain ⟨_,ok⟩ := proof.history cfg
  obtain ⟨_,got,seen⟩ := ok.throughout (packed ∘ pick) n
  rw [←Starting.encoded] at reached
  cases Option.some.inj (got.symm.trans reached)
  exact C.Service.Body.Scheduling.Threads.follows seen.invariant live next

theorem Certificate.owned (proof : Certificate c m) (reached : Starting.run m.defs cfg proof.body pick n = some s)
    (normal : s.1 ≠ .exit 70) :
    ∃ es, Recorded m.defs proof.body.input cfg pick n es s ∧
      (∀ path point, handles path point es = joined path es ++ outstanding point (atPath s path)) ∧
      (∀ path, ¬Below s path path) := by
  obtain ⟨es,t,at_,log⟩ := proof.records cfg pick n
  cases Option.some.inj (at_.symm.trans reached)
  exact ⟨es,log,fun p => (log.path p).handles (log.normal normal),log.acyclic⟩

theorem Certificate.completed (proof : Certificate c m)
    (out : (driver m.defs pick .effect).worker cfg proof.body.input n = some w) :
    ∃ es t, Starting.run m.defs cfg proof.body pick n = some t ∧ Recorded m.defs proof.body.input cfg pick n es t ∧
      result proof.body.input.slots.length t = some w ∧ (∀ path point, handles path point es = joined path es) := by
  obtain ⟨es,t,at_,log⟩ := proof.records cfg pick n
  change (Starting.run m.defs cfg proof.body pick n).bind (result _) = _ at out
  rw [at_] at out
  have last : result proof.body.input.slots.length t = some w := out
  refine ⟨es,t,at_,log,last,?_⟩
  rcases t with ⟨task,z⟩
  cases task <;> try contradiction
  exact log.returned rfl

end Vive.Compiler.Service.Worker.Threads
