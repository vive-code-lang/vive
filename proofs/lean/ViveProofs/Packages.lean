-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface
import ViveProofs.Packages.Records.Native
import ViveProofs.Packages.Codec.Input
import ViveProofs.Packages.Codec.Text.Pipeline
import ViveProofs.Packages.Codec.Memo.Pipeline
import ViveProofs.Packages.Codec.Recovery.Published
import ViveProofs.Packages.Publication.Sites
import ViveProofs.Packages.Publication.Applications
import ViveProofs.Packages.Loans.Instances
import ViveProofs.Packages.NativeLayout.Validated
import ViveProofs.Packages.Retained.ScalarValues
import ViveProofs.Packages.Pipeline
import ViveProofs.Packages.Permission
import ViveProofs.Packages.Registrations
import ViveProofs.Packages.Resolution
import ViveProofs.Packages.Resolution.Arity
import ViveProofs.Packages.Resolution.Roles.Package
import ViveProofs.Packages.Origins
import ViveProofs.Packages.Instances.Dispatch
import ViveProofs.Packages.Instances.Witness.Named
import ViveProofs.Packages.Calls
import ViveProofs.Packages.Storage.Applications
import ViveProofs.Packages.Storage.Publication
import ViveProofs.Packages.Operations
import ViveProofs.Packages.Grants.Sites
import ViveProofs.Packages.Grants.Region
import ViveProofs.Packages.BodyGrants
import ViveProofs.Packages.Runtime
import ViveProofs.Packages.Promises
import ViveProofs.Packages.Replay
import ViveProofs.Packages.Slice
import ViveProofs.Packages.Receipts
import ViveProofs.Packages.Reselection.Receipts
import ViveProofs.Packages.Symbol
import ViveProofs.Packages.Colocation

/-! VC-012/015/017. The production package linker reads decoded units and retained sources.
    A validated entry has a closed set of callees. Its finite reference traces
    depend only on providers in the instantiated source call graph. -/
namespace ViveProofs.Packages
open Vive.Core Vive.Core.Reference

namespace Translation
variable (t : Translation units sources root)

/-- Every call site reached by the reference machine resolves. At a
    provider, the original declaration determines its identity and
    restrictions, including the ABI and refusal policy of opaque imports. -/
theorem call_origin (entry : t.selected.graph.findProc? root = some proc)
    (seen : Provider.Prefix t.selected.graph policy oracle proc args mem initial f ks m host)
    (site : f.proc.code[f.pc]? = some (.step (.call child types actual windows) yes no)) :
    ∃ q, t.selected.graph.findProc? child = some q ∧ ∀ leaf, q.decl.nativeLeaf = some leaf →
      ProviderOrigin units t.selected.named t.selected.selection.keys.library child q leaf := by
  have inside := (called entry seen site).mem t.selected.selection.backward
  obtain ⟨q,_,hit,_⟩ := t.selected.selection.backward.lookup child inside
  exact ⟨q,hit,fun _ native => provider_origin t.selected.selection inside hit native⟩

/-- A provider reachable in the instantiated source by direct calls.
    Its implementation in the selected graph has the same identity and
    restrictions as its originating member or generated key worker. -/
def Authorized (leaf : NativeLeaf) : Prop :=
  ∃ name worker, Dependency t.selected.selection.meaning root name ∧
    t.selected.graph.findProc? name = some worker ∧ worker.decl.nativeLeaf = some leaf ∧
    ProviderOrigin units t.selected.named t.selected.selection.keys.library name worker leaf

theorem authorized (h : Imports t.selected.selection.meaning root leaf) : t.Authorized leaf := by
  obtain ⟨name,source,dep,found,declared⟩ := h
  obtain ⟨_,worker,hit,selected,both⟩ := t.selected.selection.forward.lookup name (dep.mem t.selected.selection.forward)
  cases Option.some.inj (hit.symm.trans found)
  obtain ⟨mode,⟨effects,progress⟩,_⟩ := both.header.2.2.1
  exact ⟨name,worker,dep,selected,both.header.2.1.symm.trans declared,
    declared_provider t.selected.selection found declared ⟨mode.symm,effects.symm,progress.symm⟩⟩

/-- An implementation and a specification may differ arbitrarily on
    providers outside this entry's source dependencies. Agreement on
    authorized providers suffices for both directions of translation,
    including every observed operation, suspended frame and host state. -/
theorem traces_iff {model impl : Provider.Oracle σ}
    (replies : ∀ leaf, t.Authorized leaf → model leaf = impl leaf) :
    Surface.Traces t.selected.whole.meaning root policy model args mem host trace after final ↔
      Surface.Traces t.selected.graph root policy impl args mem host trace after final := by
  rw [Surface.trace_iff t.selected.whole, ←Surface.selected_trace_iff t.selected.selection,
    ←Surface.selected_trace_iff t.selected.selection]
  exact traces_congr (fun leaf h => replies leaf (t.authorized h))

end Translation
end ViveProofs.Packages
