-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Quiet
import Vive.Core.Check.ProviderOrigin
import ViveProofs.CoreSyntax.Linked.Traverse

/-! The source worker remains in the provider pass even when
    calls in its body are redirected to forwarding workers. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core
open Result (bind_ok forIn_keeps)

structure Same (d q : Proc) : Prop where
  shape : q = {d with body := q.body}
  fixed : Quiet d.body → q.body = d.body

def Retained (d : Proc) (ps : List Proc) := ∃ q ∈ ps, Same d q

theorem Same.trans (a : Same d q) (b : Same q r) : Same d r := by
  refine ⟨by rw [b.shape,a.shape],?_⟩
  intro quiet
  have old := a.fixed quiet
  exact (b.fixed (old.symm ▸ quiet)).trans old

theorem Retained.here (mem : d ∈ ps) : Retained d ps := ⟨d,mem,rfl,fun _ => rfl⟩

private theorem Retained.more (h : Retained d ps) (extra : List Proc) : Retained d (ps ++ extra) :=
  let ⟨q,mem,same⟩ := h; ⟨q,List.mem_append_left _ mem,same⟩

private theorem extend {ps : Array Proc} (prev : Retained d ps.toList ∨ d = worker) (body : Array Line)
    (same : Quiet worker.body → body = worker.body) :
    Retained d (ps.push {worker with body}).toList := by
  rw [Array.push_toList]
  rcases prev with old | rfl
  · exact old.more _
  · exact ⟨_,List.mem_append_right _ (.head _),rfl,same⟩

theorem provider (m : d ∈ p.procs) (hit : Check.parallelProviders p headers = .ok q) : Retained d q.procs := by
  simp only [Check.parallelProviders,pure_bind] at hit
  split at hit <;> try {cases hit; exact .here m}
  split at hit <;> try {cases hit; exact .here m}
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨⟨names,workers,extra⟩,loop,hit⟩ := bind_ok hit
  cases hit
  rw [Array.toList_append]
  apply Retained.more
  refine forIn_keeps loop (fun z => Retained d z.2.1.toList) (.inr m) ?_
  intro worker state out step
  split at step
  · cases step
    exact ⟨_,rfl,fun prev => extend prev worker.body (fun _ => rfl)⟩
  rename_i active
  obtain ⟨⟨rows,_,_⟩,_,step⟩ := bind_ok step
  cases step
  refine ⟨_,rfl,fun prev => extend prev rows ?_⟩
  intro quiet
  simp [quiet.joined] at active

end ViveProofs.CoreSyntax.StorageOp.Bound
