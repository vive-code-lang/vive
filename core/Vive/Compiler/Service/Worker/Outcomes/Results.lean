-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Outcomes.Check

/-!
# Every reported native answer has a reference witness

The witness may use a different worker order. This permits
allocation and protocol receipts to vary with actual order while
preserving their exact values and public slots.
-/
namespace Vive.Compiler.Service.Worker.Outcomes

open Core Launch
open C.Service (Response)
open Runtime.Service (RunOptions)

open C.Service.Body.Scheduling (Profile Starts Recurrent Prompt Shield execution)
open Reference Interleaving
variable {c : Product p trusted opts} {model : Backend} {profile : Profile}

namespace Certificate
variable (a : Certificate c model profile)

def target (a : Certificate c model profile how) := native model a.body profile

def budget (a : Certificate c model profile how) := Schedules.maximum a.evidence.explored.values

theorem included (a : Certificate c model profile how) (got : a.target.Permits cfg r how) :
    a.source.Possible cfg r how :=
  a.source.realizes ((a.evidence.works cfg).member got)

theorem refines (got : a.target.Permits cfg r) : a.source.Permits cfg r :=
  a.source.realizes ((a.evidence.works cfg).member got)


theorem returned (got : (a.target.driver ticks).worker cfg a.body.input n = some w) :
    ∃ done, a.body.finish w = .ok done ∧ a.source.Permits cfg done.answer := by
  obtain ⟨done,hit,mem⟩ := (a.evidence.works cfg).returns got
  exact ⟨done,hit,a.source.realizes mem⟩

/-- A completed native order exhibits an actual finite reference
    schedule producing the same decoded service answer. -/
theorem reference (got : a.target.Permits cfg r) :
    ∃ ticks s held banks w,
      Schedule.run c.graph.declineAssembly cfg (policy cfg)
        (Wrapper.initial c.graph.declineAssembly a.source.root a.source.grants).1
        (Wrapper.initial c.graph.declineAssembly a.source.root a.source.grants).2 ticks = .ok (.returned s held banks,w) ∧
      Wrapper.expected model.observe (Launch.encode a.source.root (Scheduler.report s held banks w)) = .ok r := by
  obtain ⟨ts,s,h,b,w,hit,report⟩ := a.refines got
  exact ⟨ts,s,h,b,w,hit,by simpa [Source.answer,a.mode] using report⟩

/-- A completed reference witness ensures that every recurrent native
    order returns some permitted source outcome. -/
theorem completes (sampled : a.source.observed a.samples cfg ≠ []) (fair : Recurrent ticks) :
    ∃ r, a.source.Permits cfg r ∧ ∃ d, (Prompt ticks → d ≤ a.budget) ∧
      ∀ k ≥ d, Worker.target (a.target.driver ticks) a.body cfg k = .ok (some r) := by
  obtain ⟨r,mem,d,le,ok⟩ := (a.evidence.works cfg).completes sampled fair
  exact ⟨r,a.source.realizes mem,d,le,ok⟩

theorem protection (safe : profile.separate)
    (seen : execution model.defs cfg a.body ticks n profile.granularity = some s) :
    C.Service.Body.Scheduling.Inventory.Separated s.2 s.1 ∧ Shield model.defs s :=
  (a.evidence.works cfg).protection safe seen

end Certificate

end Vive.Compiler.Service.Worker.Outcomes
