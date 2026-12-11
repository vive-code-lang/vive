-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Paths
import ViveProofs.Packages.BankWrites.Conflicts
import ViveProofs.Packages.Placement

/-! The analyses used in placement all finish on a retained ordinary
    source graph. Preparation then depends on selection, authority and
    admission of the requested host adapters. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open NativeWorkers (Basis)

theorem policy_iff (g : Checked) (x : CallPolicy) : (∃ r, g.callRestrictions [] x = .ok r) ↔
    ∀ q ∈ g.procs, q.LocalBody → ∀ pc, ProcFlow.Visited q.code pc → pc < q.code.size := by
  simp only [Checked.callRestrictions_iff,CheckedProc.callSites_ok_iff]

def Materialized (g : Checked) := ∀ q ∈ g.procs, q.decl.params = [] ∧ q.callSites.isOk

theorem materialized {p : Checked} (selected : p.specializeRoots roots = .ok (g,[])) : Materialized g := by
  intro q m
  obtain ⟨ok,live⟩ := (KeyLower.sourceGraphWith_results (search selected)).2.2.2 q m
  simp only [KeyLower.reusableBody,Bool.and_eq_true,List.isEmpty_iff] at ok
  refine ⟨ok.1.1.1.1,?_⟩
  unfold CheckedProc.callSites
  unfold CheckedProc.allReachable at live
  cases e : q.bodyFlow
  · rw [e] at live; cases live
  · rfl

theorem Materialized.renamed (h : Materialized g) (idx : WorkerIndex) : Materialized (idx.rename g) := by
  intro s m
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨params,valid⟩ := h q mem
  refine ⟨params,?_⟩
  rw [Rebase.sites]
  cases e : q.callSites <;> rw [e] at valid
  · cases valid
  · rfl

theorem Materialized.procedures (h : Materialized g) : BankWrites.Concrete g.proceduresByName := by
  intro n q hit
  rw [Typing.Contracts.indexed,Checked.findProc?_eq] at hit
  exact (h q (List.mem_of_find?_eq_some hit)).1

theorem Materialized.policy (h : Materialized g) (x : CallPolicy) : ∃ r, g.callRestrictions [] x = .ok r :=
  (Checked.callRestrictions_iff g x).mpr (fun q m => (h q m).2)

theorem place (prep : Workers.prepare p (rootsFor selection exports) trusted archive = .ok w)
    (usable : Materialized w.graph) (hosts : w.checkHosts exports (Selection.mask selection) = .ok ()) :
    ∃ l, Placement.prepare p exports trusted summaries objects archive closed selection separate shareRows = .ok l ∧ l.workers = w := by
  obtain ⟨_,_,b⟩ := NativeWorkers.basis prep
  obtain ⟨_,fault⟩ := usable.policy .noFault
  obtain ⟨_,safe⟩ := usable.policy .concurrent
  obtain ⟨_,iso⟩ := usable.policy .isolated
  obtain ⟨_,grants,_⟩ := Grants.authorized b.grants
  let single := hostOnly closed exports archive
  let head := Layout.head w exports separate
  let images := w.rowImages (single && shareRows) (Layout.deps w)
  obtain ⟨c,conv,_⟩ := BankRoots.prepare w (Layout.flags w) single (Layout.describeNodes w closed single head images) objects selection head
  have named : BankWrites.Concrete w.byName := b.lookup.symm ▸ usable.procedures
  obtain ⟨_,writes⟩ := named.finishes w.graph c.banked
  unfold Layout.describeNodes images head Layout.head Layout.deps Layout.flags Layout.editors single at conv
  simp only [Placement.prepare,prep,hosts,Checked.callPolicies_eq,fault,safe,iso,grants,conv,writes,bind,Except.bind]
  exact ⟨_,rfl,rfl⟩

theorem place_iff (prep : Workers.prepare p (rootsFor selection exports) trusted archive = .ok w)
    (plain : w.named = []) :
    (∃ l, Placement.prepare p exports trusted summaries objects archive closed selection separate shareRows = .ok l) ↔
      w.checkHosts exports (Selection.mask selection) = .ok () := by
  constructor
  · rintro ⟨l,run⟩
    have h := Layout.derived run
    exact Except.ok.inj (h.prepared.symm.trans prep) ▸ h.hosts
  · intro host
    obtain ⟨_,_,b⟩ := NativeWorkers.basis prep
    have usable : Materialized w.graph := b.renamed.symm ▸ (materialized (selected b plain)).renamed _
    obtain ⟨l,ok,_⟩ := place prep usable host (objects := objects) (summaries := summaries) (closed := closed)
    exact ⟨l,ok⟩

end ViveProofs.Packages.Reselection
