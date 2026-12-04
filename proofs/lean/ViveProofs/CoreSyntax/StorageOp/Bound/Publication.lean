-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Expand
import ViveProofs.CoreSyntax.StorageOp.Bound.Slices
import Vive.Core.Check.Visibility

/-! The primary worker in a closed check, from input expansion
    through provider redirection and lexical publication. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core Admission

structure Published (d q : Proc) : Prop where
  shape : q = {d with name := q.name,body := q.body,callback := q.callback,byteMap := q.byteMap}
  fixed : Quiet d.body → q.body = d.body

theorem Published.ready (p : Published d q) (h : Ready d) : Ready q := by
  rw [p.shape]
  exact ⟨⟨h.context.slots,h.context.bindings,h.context.labels⟩,h.regular,h.flat,h.scalar⟩

private theorem Same.published (same : Same d q) : Published d q :=
  ⟨by rw [same.shape],same.fixed⟩

private theorem Published.renamed (pub : Published d q) (renamed : (v : Proc) = {q with name := v.name}) : Published d v := by
  rw [renamed]
  exact ⟨by rw [pub.shape],pub.fixed⟩

private theorem Published.retained (pub : Published d q) (kept : Preserved q v) : Published d v := by
  rw [kept]
  exact ⟨by rw [pub.shape],pub.fixed⟩

def Installed (original d : Proc) := ∃ e, expandInput false original = .ok e ∧ Published e d

theorem published (t : ScopeTrace p false {} none b) (mem : d ∈ p.procs) (src : Ready d) (plain : d.byteMap = none) :
    ∃ q ∈ b.source.procs, Installed d q ∧ Ready q := by
  have inputs := Linked.mapped _ _ t.expand
  obtain ⟨e,run⟩ := inputs.1 d mem
  have ready := expand src plain run
  have inside := (inputs.2 e).mpr ⟨d,mem,run⟩
  obtain ⟨v,m,a⟩ := provider (p := {p with procs := t.expanded}) inside t.providers
  obtain ⟨r,k,z⟩ := slices m (a.published.ready ready).flat t.split
  let worker := t.localScope.installed r
  have inScope : worker ∈ t.localScope.procs := by
    rw [(ProcedureScope.bind_lexical t.bind).ordered]
    exact List.mem_map_of_mem k
  have renamed := (a.trans z).published.renamed (ProcedureScope.installed_shape t.bind k)
  obtain ⟨q,hit,concrete⟩ := t.published worker inScope (.inl (renamed.ready ready).scalar)
  have chosen := renamed.retained concrete
  exact ⟨q,hit,⟨e,run,chosen⟩,chosen.ready ready⟩

end ViveProofs.CoreSyntax.StorageOp.Bound
