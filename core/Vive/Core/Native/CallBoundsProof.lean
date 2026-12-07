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
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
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

private theorem source_call (direct : Workers.Frame.usesDirect w pc name args windows) :
    ∃ types yes no, w.proc.code[pc]? = some (.step (.call name types args windows) yes no) := by
  obtain ⟨route,match_⟩ := Bool.and_eq_true_iff.mp direct
  have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp route).2
  subst windows
  split at match_ <;> try contradiction
  rename_i site
  obtain ⟨owner,actual⟩ := Bool.and_eq_true_iff.mp match_
  rw [beq_iff_eq.mp owner,beq_iff_eq.mp actual] at site
  exact ⟨_,_,_,site⟩

/-- Compose the selected call with a prefix of the specialized worker.
    No assumption about that worker's entry guards is needed. -/
theorem full_access
    (ran : Lowering.prepare graph entry names observe fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (passed : (inspect l).providerTables = true)
    (caller : w ∈ (l.planWorkers reader_ kernels).workers)
    (callee : q ∈ (l.planWorkers reader_ kernels).workers)
    (direct : w.toFrame.usesDirect pc q.proc.decl.name args windows)
    (rootAt : l.graph.procs.find? (·.decl.name == entry) = some root)
    (arity : values.size = root.decl.args.length)
    (parent : Provider.Arrival l.graph exec (supply l) root (entrySlots root values) w.proc start)
    (before : Provider.History l.graph exec (supply l) w.proc start pc s)
    (call : prepareCall s args windows = .ok (some (actual,parents)))
    (then_ : Provider.History l.graph exec (supply l) q.proc (entrySlots q.proc actual) dst t)
    (selected : (GuardedAccess.resolve q.toProcedure dst op .full none).1 = .proved)
    (address : Access.ofOp op = some a)
    (index : readArg t a.index = .ok k) (storage : Elision.Storage t a.owner a.kind size) :
    k.toNat + a.width ≤ size := by
  have links := (Bool.and_eq_true_iff.mp passed).1
  have r := List.mem_of_find?_eq_some rootAt
  have shape := parent.size r (by simp [entrySlots,Proc.slots,arity]) (linked_arity links (parent.member r))
  have lookup := linked_name links (CallBounds.planned ((prepared ran).route callee).1).1
  obtain ⟨_,_,_,site⟩ := source_call direct
  exact provider_frame ran passed callee selected address rootAt arity
    (.called parent before .current site call lookup) then_
    (direct_dispatch ran links caller callee direct before shape call) index storage

end Vive.Core.Native.Bounds
