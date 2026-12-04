-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Read
import Vive.C.Service.Body.Scheduling.Threads.Source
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
  texts : List String
  sources : C.Service.Body.Parser.Pthreads.verify texts m.defs
  history : Schedules.Inspected m.defs body (C.Service.Body.Scheduling.Threads.monitor m.defs)

def certify (c : Product p trusted opts) (m : Backend := backend c.unit)
    (texts := (C.Service.Body.Parser.select c.unit {observe := m.observe}).definitions) : Core.Result (Certificate c m) := do
  let main ← Wrapper.read c.unit c.workers m.observe
  let some ok := Schedules.inspect m.defs main.body (C.Service.Body.Scheduling.Threads.monitor m.defs) Worker.fuel
    | throw "could not establish the pthread lifecycle and stack frame retention"
  if raw : C.Service.Body.Parser.Pthreads.verify texts m.defs then return ⟨main,texts,raw,ok.down⟩
  throw "pthread site or trampoline is missing from the emitted C"

def collect (c : Product p trusted opts) (m : Backend) (texts : List String) : Option (Certificate c m) := do
  guard (m.defs.any fun fn => fn.proc.blocks.any fun b => b.2.last matches .fork _)
  (certify c m texts).toOption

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

theorem Certificate.source (proof : Certificate c m) (log : Recorded m.defs proof.body.input cfg pick k (past ++ e::future) t)
    (retired : e.action = .retire key l r) (started : key.parallel) :
    (∃ born ∈ past, born.path = e.path ∧ born.action = .create key) ∧
      C.Service.Body.Parser.Pthreads.Describes proof.texts key.saved.parent.frame.fn key.saved.parent.frame.next key.saved.site := by
  obtain ⟨born,mem,at_,issued,s,created,known⟩ := log.join_origin retired started
  exact ⟨⟨born,mem,at_,issued⟩,C.Service.Body.Parser.Pthreads.verified proof.sources known created.2.2.1⟩

end Vive.Compiler.Service.Worker.Threads
