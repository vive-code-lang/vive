-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Read
import Vive.C.Service.Body.Scheduling.Threads.Source
import Vive.C.Service.Body.Scheduling.Threads.Owners
import Vive.C.Service.Body.Scheduling.Threads.Generations
import Vive.Compiler.Service.Worker.Schedules.Inspect

/-!
# Certifying the pthread lifecycle of emitted workers

Check each reached creation, capture, invocation and join.
The parent activation and its original automatic lifetimes
survive until both arms have returned.
-/
namespace Vive.Compiler.Service.Worker.Threads

open C.Service.Body (Definitions)
open C.Service.Body.Scheduling
open Runtime.Service (RunOptions)
open C.Service.Body.Scheduling.Threads (Recorded Follows handles joined Below atPath outstanding)

structure Certificate (defs : Definitions) (main : C.Service.Wrapper) (texts : List String) : Prop where
  sources : C.Service.Body.Parser.Pthreads.verify texts defs
  history : Schedules.Inspected defs main (C.Service.Body.Scheduling.Threads.monitor defs)

def inspection (defs : Definitions) (main : C.Service.Wrapper) (texts : List String) :
    Schedules.Inspection defs main (Option (PLift (Certificate defs main texts))) :=
  let fork := defs.any fun fn => fn.proc.blocks.any fun b => b.2.last matches .fork _
  if ok : fork && C.Service.Body.Parser.Pthreads.verify texts defs then
    .request (C.Service.Body.Scheduling.Threads.monitor defs) fun h => ⟨(Bool.and_eq_true_iff.mp ok).2,h⟩
  else .ready none

variable {defs : Definitions} {main : C.Service.Wrapper}

theorem Certificate.records (proof : Certificate defs main texts) (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) :
    ∃ es t, Starting.run defs cfg main pick n = some t ∧ Recorded defs main.input cfg pick n es t :=
  C.Service.Body.Scheduling.Threads.records (proof.history cfg).choose_spec pick n

theorem Certificate.selected (proof : Certificate defs main texts) (reached : Starting.run defs cfg main pick n = some s)
    (live : s.1.stopped = false) (next : (step defs i b s).run cfg = some z) :
    Follows defs s (C.Service.Body.Scheduling.Threads.mark s (i,b)) z :=
  C.Service.Body.Scheduling.Threads.follows (proof.history.reached reached) live next

theorem Certificate.owned (proof : Certificate defs main texts) (reached : Starting.run defs cfg main pick n = some s)
    (normal : s.1 ≠ .exit 70) :
    ∃ es, Recorded defs main.input cfg pick n es s ∧
      (∀ path point, handles path point es = joined path es ++ outstanding point (atPath s path)) ∧
      (∀ path, ¬Below s path path) := by
  obtain ⟨es,t,at_,log⟩ := proof.records cfg pick n
  cases Option.some.inj (at_.symm.trans reached)
  exact ⟨es,log,fun p => (log.path p).handles (log.normal normal),log.acyclic⟩

theorem Certificate.completed (proof : Certificate defs main texts)
    (out : (driver defs pick .effect).worker cfg main.input n = some w) :
    ∃ es t, Starting.run defs cfg main pick n = some t ∧ Recorded defs main.input cfg pick n es t ∧
      result main.input.slots.length t = some w ∧ (∀ path point, handles path point es = joined path es) := by
  obtain ⟨es,t,at_,log⟩ := proof.records cfg pick n
  change (Starting.run defs cfg main pick n).bind (result _) = _ at out
  rw [at_] at out
  have last : result main.input.slots.length t = some w := out
  refine ⟨es,t,at_,log,last,?_⟩
  rcases t with ⟨task,z⟩
  cases task <;> try contradiction
  exact log.returned rfl

theorem Certificate.source (proof : Certificate defs main texts) (log : Recorded defs main.input cfg pick k (past ++ e::future) t)
    (retired : e.action = .retire key l r) (started : key.parallel) :
    (∃ born ∈ past, born.path = e.path ∧ born.action = .create key) ∧
      C.Service.Body.Parser.Pthreads.Describes texts key.saved.parent.frame.fn key.saved.parent.frame.next key.saved.site := by
  obtain ⟨born,mem,at_,issued,s,created,known⟩ := log.join_origin retired started
  exact ⟨⟨born,mem,at_,issued⟩,C.Service.Body.Parser.Pthreads.verified proof.sources known created.2.2.1⟩

end Vive.Compiler.Service.Worker.Threads
