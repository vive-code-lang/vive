-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Prefix.Run
import Vive.Compiler.Correspondence.Tasks.Prefix.Transfer
import Vive.Core.Reference.Interleaving.Execution

namespace Vive.Compiler.Correspondence.Tasks.Prefix
open Core Reference

open Interleaving.Schedule (run run_append)
open Interleaving.Execution (start)
open Interleaving (noGrants)

variable {s : Plan} {v : Values} {p : Checked} {q : CheckedProc}

theorem Setup.arrives (c : Setup s p q) (args : Provided v q s.inputs s.root slots) :
    ∃ n task, run p cfg policy (start q slots banks) world (List.replicate n 0) = .ok (task,world) ∧
      Decision q c.path.exit v banks (s.fits v) task := by
  unfold start
  rw [Interleaving.Entry.ungranted _ c.free]
  unfold Plan.fits
  rw [←c.guards]
  exact c.path.route.result args.knows

/-- A failed domain or window check refuses in the caller itself.
    Memory and service state are exactly the initial world. -/
theorem Setup.refuses (c : Setup s p q) (args : Provided v q s.inputs s.root slots)
    (failed : s.fits v = false) :
    ∃ n out, run p cfg policy (start q slots banks) world (List.replicate n 0) =
      .ok (.returned (.returned false out) noGrants banks,world) := by
  obtain ⟨n,t,ran,h⟩ := c.arrives (cfg := cfg) (policy := policy) (banks := banks) (world := world) args
  rw [failed] at h
  cases h
  exact ⟨n,_,ran⟩

/-- Passing the lexical domain and window checks supplies the helper
    with the original root and the pivots determined by the authored
    endpoints. The caller is parked on the helper's stack. -/
theorem Setup.enter (c : Setup s p q) (args : Provided v q s.inputs s.root slots) (fits : s.fits v) :
    ∃ n w supplied stack bs saved, run p cfg policy (start q slots banks) world (List.replicate n 0) =
        .ok (.active (Partition.original c.helper.proc supplied stack bs saved),w) ∧
      Partition.Inputs (targets s.children) (finalJob s.foreground) c.path.exit.args.length v.base supplied
        ((ranges v s.children).map (Partition.threshold s.dir)) ∧ c.path.exit.retains v supplied ∧ w.memory = world.memory := by
  obtain ⟨n,t,ran,h⟩ := c.arrives (cfg := cfg) (policy := policy) (banks := banks) (world := world) args
  rw [fits] at h
  cases h with
  | @ready out known =>
    have inputs := c.path.exit.inputs c.nonempty c.root c.cuts known fits
    obtain ⟨bs,w,call,mem⟩ := Interleaving.enterCall (cfg := cfg) (policy := policy) (banks := banks)
      (w := world) (stack := []) (saved := []) c.path.route.site (prepare_empty out _) c.helper.found c.helper.plain c.call
    refine ⟨n+1,w,c.path.exit.arguments out,?_⟩
    rw [←List.replicate_append_replicate,run_append,ran]
    simp only [List.replicate_succ,List.replicate_zero,run,Scheduler.step,Scheduler.visit,atPC,
      bind,Except.bind,call]
    exact ⟨_,bs,_,rfl,inputs,fun _ _ sent => c.path.exit.read known sent,mem⟩

/-- From the selected entry, the lexical checks suffice to launch
    all workers under a policy allowing forks. One concrete order
    selects the left continuation until each worker has its view. -/
theorem Setup.realizes (c : Setup s p q) (args : Provided v q s.inputs s.root slots)
    (fits : s.fits v) (size : v.base.length < UInt64.size) (allowed : policy.admitParallel) :
    ∃ n t w, run p cfg policy (start q slots banks) world (List.replicate n 0) = .ok (t,w) ∧
      s.issued v t ∧ w.memory = world.memory := by
  obtain ⟨k,w,inputs,stack,bs,saved,ran,sent,read,mem⟩ := c.enter (cfg := cfg) (policy := policy) (banks := banks)
    (world := world) args fits
  obtain ⟨task,u,loaded,issued,payloads,kept⟩ := c.tree.delivers (cfg := cfg) (world := w) (stack := stack)
    (banks := bs) (saved := saved) (Plan.tiles c.linked_ size fits)
    (by simp [remaining,finalJob]) sent size allowed
  refine ⟨k+5*(targets s.children).length,task,u,?_,⟨issued,c.records.captured read payloads⟩,kept.trans mem⟩
  rw [←List.replicate_append_replicate,run_append,ran]
  exact loaded

end Vive.Compiler.Correspondence.Tasks.Prefix
