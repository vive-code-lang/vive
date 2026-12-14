-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Scope
import ViveProofs.CoreSyntax.StorageOp.Authored.Worker

/-! The raw worker supplies the initial inventory, from which
    private working copies and projected places are derived. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core (Proc)

private def names (q : Proc) := q.valueInputs ++ q.stagedResults

theorem worker (src : Linked.AuthoredWorker ms v m d p) : Context p := by
  obtain ⟨slots,labs⟩ := Authored.worker src
  refine ⟨fun s m => (slots s m).imp_left .inl,?_,labs⟩
  obtain ⟨_,hd,sig,read⟩ := src.typed
  have same := congrArg names (Body.finished read).header
  change names p = names hd at same
  have initial := congrArg names sig.result
  change names hd = (src.source.frame.formals.filter (·.byValue)).map (·.name) ++ [] at initial
  intro n mem
  change n ∈ names p at mem
  rw [same,initial,List.append_nil] at mem
  obtain ⟨f,kept,rfl⟩ := List.mem_map.mp mem
  exact public_ (Authored.original (src.prepared.individuals.names f (List.mem_filter.mp kept).1))

end ViveProofs.CoreSyntax.StorageOp.Prepared
