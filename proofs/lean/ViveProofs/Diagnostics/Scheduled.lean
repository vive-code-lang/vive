-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Fault
import ViveProofs.Diagnostics.Program

/-! VC-018. Every fault returned by a certified callable graph has a
    source instruction. In the scheduled case identify the tick, task
    path and activation raising the fault before join propagation. -/
namespace ViveProofs.Diagnostics
open Vive.Core Reference Interleaving
open Scheduling.Fault (Raised faultAt begin)
open Vive.Compiler.Correspondence.Scheduling (action)

/-- The actual faulting worker and PC, exact message and original
    instance, declaration and token in the captured source text. -/
structure Issuer (c : Report files root) (f : Machine.Frame) (msg : String) : Prop where
  found : c.graph.findProc? f.proc.decl.name = some f.proc
  site : f.proc.code[f.pc]? = some .fault
  diagnostic : msg = (siteAt f.proc f.pc).message
  source : ∃ i, Nonempty (Origin files c.input c.named f.proc f.pc i)

/-- A prefix of the stock scheduler's actual visit order selects this
    activation. The prefix includes all parked workers and their state. -/
def Visited (p : Checked) (root : CheckedProc) (args : Slots) (policy : RunPolicy)
    (fuel : Nat) (m : Memory) (worker : Scheduler.Activation) (msg : String) : Prop :=
  let grants := Vive.Runtime.Service.Grants.ofEntry root.decl.capabilities.entry.model
  let (banks,w) := Scheduler.privateBanks {protocols := grants.shared,memory := m}
    (Vive.System.initial args.size).toArray root.decl.locals.length
  ∃ count ≤ fuel, ∃ (pre : List Nat) (tick : Nat) (suffix : List Nat)
    (tree : Scheduler.Task) (world : Scheduler.World) (path : List Bool), List.range count = pre ++ tick :: suffix ∧
    Vive.Core.Reference.Interleaving.Schedule.run p {} policy (begin root args (grants.initial 17) banks) w pre = Except.ok (tree,world) ∧
    Hosted.focus path tree = some worker ∧ action tick tree = some (faultAt worker.frame.proc.decl.name path) ∧
    Raised p worker world.memory msg

/-- The reached issuing frame, preserving which runner was selected
    and the event leading to its source diagnostic. -/
inductive Issue (c : Report files root) (proc : CheckedProc) (args : Slots) (policy : RunPolicy)
    (fuel : Nat) (initial final : Memory) (msg : String) : Machine.Frame → Prop where
  | serial (selected : c.graph.procs.any Capabilities.usesSchedule = false)
      (fault : Fault c.graph proc policy Provider.closed args initial () f ks before final ()) :
      Issue c proc args policy fuel initial final msg f
  | scheduled {worker : Scheduler.Activation} (selected : c.graph.procs.any Capabilities.usesSchedule)
      (visit : Visited c.graph proc args policy fuel initial worker msg) :
      Issue c proc args policy fuel initial final msg worker.frame

theorem Report.raised {worker : Scheduler.Activation} (c : Report files root) (scheduled : c.graph.procs.any Capabilities.usesSchedule)
    (hit : Raised c.graph worker m msg) : Issuer c worker.frame msg := by
  obtain ⟨_,_,_,_,origin⟩ := c.origins.worker scheduled hit.resolved hit.site
  exact ⟨hit.resolved,hit.site,hit.message,_,origin⟩

/-- The fault in a completed callable run originates at one actual
    visit to the indicated source instruction. -/
theorem Report.callableOrigin (c : Report files root) (found : c.graph.findProc? root = some proc)
    (ran : Scheduler.callable c.graph proc args policy fuel m = .ok (.fault msg,n)) :
    ∃ f, Issuer c f msg ∧ Issue c proc args policy fuel m n msg f := by
  cases selected : c.graph.procs.any Capabilities.usesSchedule with
  | false =>
    obtain ⟨actual,_,f,_,_,_,_,entry,_,fault,_,_,_,reported,source⟩ := c.callable found selected ran
    cases Option.some.inj (entry.symm.trans found)
    exact ⟨f,⟨reached_worker found fault.reached,fault.instruction,reported,_,source⟩,.serial selected fault⟩
  | true =>
    obtain ⟨count,bound,pre,tick,suffix,tree,world,order,prefix_,path,worker,focus,pick,hit⟩ :=
      Scheduling.Fault.callable found selected ran
    exact ⟨worker.frame,c.raised selected hit,.scheduled selected
      ⟨count,bound,pre,tick,suffix,tree,world,path,order,prefix_,focus,pick,hit⟩⟩

end ViveProofs.Diagnostics
