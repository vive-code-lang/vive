-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Reference.Custody
import Vive.Compiler.Check
import Vive.Core.KeyLower

/-! Load a service through the production compiler, restrict it to
    `main`, and select the Reference path. The certificate binds the
    protocol plan to that precise graph and its entry grants. -/
namespace ViveProofs.Protocols.Reference

open Vive
open Core.Reference.Interleaving.Authority (Plan Action Trace Seen boot Path Retired FaultAware certifyUnwind)
open Core.Reference.Scheduler (Task World)
open Runtime.Service (Grants)
variable {id : Nat} {p : Core.Checked}

def graph (files : Source.Files) (root : String := "main") : Core.Result Core.Checked := do
  let input ← Compiler.fromFiles files
  return (← input.reachable root).declineAssembly

structure Service (files : Source.Files) where
  program : Core.Checked
  source : graph files = .ok program
  q : Core.CheckedProc
  grants : Grants
  entry : Compiler.Service.entry program = .ok (q,grants)
  plan : Plan program

def service (files : Source.Files) : Core.Result (Service files) :=
  match src : graph files with
  | .error e => .error e
  | .ok p => match found : Compiler.Service.entry p with
    | .error e => .error e
    | .ok (q,g) => do
      let plan ← (Core.Reference.Interleaving.Authority.certify p).mapError (·.reason)
      return ⟨p,src,q,g,found,plan⟩

def Service.initial (s : Service files) : Task × World :=
  boot s.q (Array.replicate s.q.decl.args.length none) s.grants
    {regions := s.program.byteData.map ByteArray.mk} 17

/-- Every issued certificate establishes the journal specification for
    every path starting in the service's actual initial state. -/
theorem Service.history (s : Service files)
    (prefix_ : Path s.program s.initial.1 s.initial.2 cmds t w) :
    Snapshot s.grants 17 (journal cmds) t w.protocols :=
  mixed_history s.plan s.entry prefix_

theorem Service.requests (s : Service files) (path : Path s.program s.initial.1 s.initial.2 cmds t w) :
    ∃ f, Interface.Settlement.Session.fresh.follow (Core.Reference.Interleaving.Authority.requests cmds) = some f ∧
      w.protocols.2.2 = f.store 17 := by
  have e := Core.Reference.Interleaving.Authority.entry_spec s.entry
  obtain ⟨f,trace,_,agree⟩ := Core.Reference.Interleaving.Authority.request_path s.plan e.member e.fresh path
  exact ⟨f,trace,agree⟩

/-- Verifying the fault classification adds unique transaction custody
    and retirement on every explicit stop. -/
theorem Service.custody (s : Service files) (issued : (certifyUnwind s.program).isOk)
    (path : Path s.program s.initial.1 s.initial.2 cmds t w) :
    Custody s.grants 17 (journal cmds) t w.protocols := by
  cases checked : certifyUnwind s.program with
  | error e => simp [checked,Except.isOk,Except.toBool] at issued
  | ok cert => exact Reference.custody cert.val cert.property s.entry path

/-- The stock executable runner's reported store is the journal at the
    end of an actual path. The tag can indicate success or refusal. -/
theorem Service.execute (s : Service files)
    (done_ : Core.Reference.Scheduler.execute s.program s.q (Array.replicate s.q.decl.args.length none)
      s.grants cfg policy fuel {regions := s.program.byteData.map ByteArray.mk} = .ok out) :
    ∃ ticks banks w,
      Core.Reference.Interleaving.Schedule.run s.program cfg policy s.initial.1 s.initial.2 ticks =
        .ok (.returned out.stop out.held banks,w) ∧
      Snapshot s.grants 17
        (journal (Core.Reference.Interleaving.Authority.history s.program cfg policy s.initial.1 s.initial.2 ticks))
        (.returned out.stop out.held banks) out.protocols := by
  obtain ⟨ticks,banks,w,ran,_,store⟩ := Core.Reference.Interleaving.Schedule.executed_state done_
  refine ⟨ticks,banks,w,ran,?_⟩
  rw [← store]
  exact s.history (Path.stock ran)

end ViveProofs.Protocols.Reference
