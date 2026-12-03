-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Witness
import ViveProofs.Concurrency.Communication.Service.Stock
import ViveProofs.Concurrency.Interference.Full
import Vive.Compiler.Inspect

/-! A frame-local arm permits the full-state theorem even if
    recursive calls revisit a procedure. A symbolic stock run
    supplies the first completion under each configuration. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

open Interference (Source)
open Interference.Full (Connection)
open Runnable (grants)
open Waiting.Network (entry_inputs)

private theorem independent (made : Vive.Compiler.Service.entry p.declineAssembly = .ok (q,grants q))
    (conn : Interference.Full.Connection ((input p.declineAssembly q).source cfg))
    (done : Ordinary (((input p.declineAssembly q).source cfg).run (List.range 100000))) :
    ∃ report, Agreement p q cfg report := by
  obtain ⟨ok,slots,h,b,w,first⟩ := done
  let out := Scheduler.report (.returned ok slots) h b w
  let value := text q out ok slots
  have stock : Scheduler.execute p.declineAssembly q (args q) (grants q) cfg (policy cfg) 100000 (memory p.declineAssembly) = .ok out :=
    Schedule.executed_iff.mpr ⟨_,_,_,_,first,rfl⟩
  refine ⟨value,?_,?_,?_⟩
  · unfold args policy memory at stock
    simp only [Vive.Compiler.Service.run,made,stock,bind,Except.bind]
    rfl
  · intro _ _ _ _ _ other
    obtain ⟨lower,upper⟩ := conn.result first other
    cases upper (lower rfl)
    rfl
  · intro turn _
    have lower := (conn.result first first).1 rfl
    have answer := conn.run first (ys := (List.range 100000).map turn) (by simpa only [List.length_map] using lower)
    exact ⟨100000,_,_,_,_,answer,rfl⟩

def Statement (p : Checked) (q : CheckedProc) := ∀ cfg, ∃ report, Agreement p q cfg report

private def localPlan (p : Checked) (q : CheckedProc) (ready : Vive.Compiler.Service.entry p.declineAssembly = .ok (q,grants q)) :
    Result (PLift (Statement p q)) := do
  let graph := p.declineAssembly
  let c ← Interference.Full.certify (Vive.Compiler.Inspect.declarations graph) graph "main"
  let start := Runnable.boot q (args q) (memory graph)
  let seen ← witness graph 100000 start.1 start.2
  have same := Option.some.inj ((Authority.entry_spec ready).root.symm.trans c.scope.resolved)
  return ⟨by
    intro cfg
    have conn : Interference.Full.Connection ((input graph q).source cfg) := by
      rw [same]
      exact c.connect (same ▸ (entry_inputs ready).2)
    exact independent ready conn (seen.down cfg)⟩

private def communication (p : Checked) (q : CheckedProc) (ready : Vive.Compiler.Service.entry p.declineAssembly = .ok (q,grants q)) :
    Result (PLift (Statement p q)) := do
  let graph := p.declineAssembly
  let r ← Communication.plan (Vive.Compiler.Inspect.declarations graph) graph "main"
  let some b := r.network.budget? | throw "unable to bound the service control graph"
  if enough : b.fuel ≤ 100000 then
    have root := Option.some.inj ((Authority.entry_spec ready).root.symm.trans r.scope.resolved)
    let checked ← check r b (root ▸ (entry_inputs ready).2)
    return ⟨by
      intro cfg
      rw [root] at ready ⊢
      obtain ⟨_,ok⟩ := checked.down cfg
      exact agreement ready (b.complete r.ready r.closed) enough ok⟩
  throw "the network bound exceeds the stock service budget"

def assess (p : Checked) (q : CheckedProc) (ready : Vive.Compiler.Service.entry p.declineAssembly = .ok (q,grants q)) :
    Result (PLift (Statement p q)) :=
  match communication p q ready with
  | .ok result => .ok result
  | .error why =>
    match localPlan p q ready with
    | .ok result => .ok result
    | .error _ => .error why

end ViveProofs.Concurrency.Communication.Service
