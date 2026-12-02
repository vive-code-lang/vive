-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.BoundsProof
import Vive.Core.CallBounds

namespace Vive.Core.Native.Bounds
open Reference Optimizer

theorem Provenance.route (h : Provenance l root ctx)
    (selected : w ∈ (l.planWorkers reader_ kernels).workers) : w.toFrame.Routed l.graph := by
  obtain ⟨_,worker,rfl⟩ := List.mem_map.mp selected
  exact Workers.select_routed h.routed worker

private theorem named (ok : linked l) (first : x ∈ l.graph.procs) (second : y ∈ l.graph.procs)
    (same : x.decl.name = y.decl.name) : x = y := by
  have atName := linked_name ok first
  rw [same,linked_name ok second] at atName
  exact Option.some.inj atName.symm

/-- A specialized call emitted by this lowering carries its own gate.
    Provider replies may be arbitrary. Only a checked body can preserve a
    capacity for an owner supplied as an argument. -/
theorem direct_dispatch
    (ran : Lowering.prepare graph entry names observe fresh loans layout inputs policy opts separate imports abi = .ok l)
    (linked_ : linked l) (caller : w ∈ (l.planWorkers reader_ kernels).workers)
    (callee : q ∈ (l.planWorkers reader_ kernels).workers)
    (direct : w.toFrame.usesDirect pc q.proc.decl.name args windows)
    (history : Provider.History l.graph exec grant w.proc start pc s)
    (shape : start.size = w.proc.decl.slots.length)
    (call : prepareCall s args windows = .ok (some (actual,parents))) :
    Elision.dispatched q.toWorker (entrySlots q.proc actual) .full := by
  have cw := (prepared ran).route caller
  have cq := (prepared ran).route callee
  obtain ⟨route,match_⟩ := Bool.and_eq_true_iff.mp direct
  obtain ⟨pcIn,empty⟩ := Bool.and_eq_true_iff.mp route
  obtain ⟨target,picked,called⟩ := cw.2 pc (List.contains_iff_mem.mp pcIn)
  obtain ⟨from_,found,same,original,types,yes,no,full,site,stores,⟨proof⟩⟩ :=
    (CallBounds.planned picked).2 _ _ called
  have current := named linked_ found (CallBounds.planned cw.1).1 same
  subst from_
  simp only [site,Bool.and_eq_true,beq_iff_eq] at match_
  have proc := named linked_ (CallBounds.planned picked).1 (CallBounds.planned cq.1).1 match_.1
  have chosen := CallBounds.determined picked cq.1 proc
  subst target
  rw [List.isEmpty_iff.mp empty,prepare_empty,← match_.2] at call
  cases call
  exact ⟨full,stores,proof.provider_guards history (history.frame_size.trans shape)⟩

end Vive.Core.Native.Bounds
