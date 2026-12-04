-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Outcomes.Collect
import Vive.Compiler.Service.Worker.Outcomes.Source
import Vive.Compiler.Inspect
import Vive.Core.Reference.Interleaving.Authority.Check
import Vive.Core.Reference.Interleaving.Authority.Service
import ViveProofs.Concurrency.Confluence.Graph

/-!
# Deriving the conditions for source-order coverage

The service entry supplies initial arguments and grants. A checked
frame certificate excludes explicit sibling faults on the reached
paths, and the grant plan proves that a blocked operation stutters.
-/
namespace ViveProofs.Concurrency.Communication.Service.Outcomes

open Vive.Core Reference Interleaving
open Vive.Compiler.Service
open Vive.Runtime.Service (RunOptions)
open Interference.Full (Stock)

open Vive.C.Service (Response)
open Vive.Compiler.Service.Worker.Outcomes (Source)

def monitor (x : Source p) (samples : List Response) (admitted := true) : Input Bool :=
  ⟨p.declineAssembly,x.start,(fun out => (x.answer out).toOption.any fun r => samples.contains r),admitted⟩

def Valid (x : Source p) := ∀ vals cfg admitted, Permission ((monitor x vals admitted).source cfg) ∧ Safe ((monitor x vals admitted).source cfg)

def conditions (x : Source p) : Result (PLift (Valid x)) := do
  let g := p.declineAssembly
  let auth ← (Authority.certify g).mapError reprStr
  let scope ← (Hosted.certify (Vive.Compiler.Inspect.declarations g) g "main").mapError reprStr
  let entry := Authority.entry_spec x.entry
  have root : x.root = scope.proc := Option.some.inj (entry.root.symm.trans scope.resolved)
  have grant := (Waiting.Network.entry_inputs x.entry).1
  have typed := (Waiting.Network.entry_inputs x.entry).2
  return ⟨by
    intro vals cfg admitted
    constructor <;> rintro t w ⟨ts,run⟩
    · exact ⟨_,_,_,_,(Authority.after_schedule auth entry.member entry.fresh (Launch.memory g)
        (Launch.args x.root) 17 run).1⟩
    · have issued : x.start = Runnable.boot scope.proc (Launch.args scope.proc) (Launch.memory g) := by
        simp only [Source.start,Wrapper.initial,grant,root]
        rfl
      change Schedule.run g cfg (Launch.policy cfg admitted) x.start.1 x.start.2 ts = .ok (t,w) at run
      rw [issued] at run
      exact Interference.Full.safe (Routing.activeTree (Confluence.visits (scope := scope) (root ▸ typed) run))⟩

theorem receipt {x : Source p} (ok : Valid x) (seen : check (monitor x vals admitted) cfg fuel [x.start])
    (ran : x.run cfg ticks admitted = .ok (.returned s h b,w)) :
    ∃ r ∈ vals, x.answer (Scheduler.report s h b w) = .ok r := by
  obtain ⟨authority,legal⟩ := ok vals cfg admitted
  have tested := unique seen authority legal ran
  cases reply : x.answer (Scheduler.report s h b w)
  · simp [monitor,reply,Except.toOption] at tested
  · exact ⟨_,by simpa [monitor,reply,Except.toOption] using tested,rfl⟩

end ViveProofs.Concurrency.Communication.Service.Outcomes
