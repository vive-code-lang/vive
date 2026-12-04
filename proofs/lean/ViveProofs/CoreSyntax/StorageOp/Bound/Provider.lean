-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.ProviderOrigin
import ViveProofs.CoreSyntax.Linked.Traverse

/-! The source worker remains in the provider pass even when
    calls in its body are redirected to forwarding workers. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core
open Result (bind_ok forIn_keeps)

def Same (d q : Proc) := q = {d with body := q.body}

def Retained (d : Proc) (ps : List Proc) := ∃ q ∈ ps, Same d q

theorem Same.trans (a : Same d q) (b : Same q r) : Same d r := by
  unfold Same at *
  rw [a] at b
  exact b

theorem Retained.here (mem : d ∈ ps) : Retained d ps := ⟨d,mem,rfl⟩

private theorem Retained.more (h : Retained d ps) (extra : List Proc) : Retained d (ps ++ extra) :=
  let ⟨q,mem,same⟩ := h; ⟨q,List.mem_append_left _ mem,same⟩

private theorem extend {ps : Array Proc} (prev : Retained d ps.toList ∨ d = worker) (body : Array Line) :
    Retained d (ps.push {worker with body}).toList := by
  rw [Array.push_toList]
  rcases prev with old | rfl
  · exact old.more _
  · exact ⟨_,List.mem_append_right _ (.head _),rfl⟩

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
    exact ⟨_,rfl,fun prev => extend prev worker.body⟩
  obtain ⟨⟨rows,_,_⟩,_,step⟩ := bind_ok step
  cases step
  exact ⟨_,rfl,fun prev => extend prev rows⟩

end ViveProofs.CoreSyntax.StorageOp.Bound
