-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Images
import ViveProofs.Packages.Reselection.Ready
import ViveProofs.Packages.WorkerLookup

/-! The selected graph is executable at every reachable PC of every
    worker. This includes the bodies added by rechecking key templates
    and the names retained after pruning for multiple roots. -/
namespace ViveProofs.Packages.Preparation
open Vive.Core KeyLower Vive.Compiler.Package
open ViveProofs.Typing.Producer.Templates (Library)
open Reselection (Materialized)

theorem inventory_sites (known : Instances.Workers g roots) (exact_ : WorkerLookup.Exact g) :
    ∀ q ∈ g.procs, q.callSites.isOk := by
  intro q m
  obtain ⟨i,reached,name⟩ := (known.members q.decl.name).mp ⟨q,m,rfl⟩
  obtain ⟨used,run,_⟩ := known
  have ready := Instances.covers run
  obtain ⟨_,lookup,sites⟩ := (ready.resolved i (ready.needed reached)).1
  rw [name,exact_ q m] at lookup
  cases lookup
  exact (CheckedProc.callSites_ok_iff q).mpr sites

theorem sites {p : Checked} (ran : p.specializeRoots roots imageLayout = .ok (g,named)) :
    ∀ q ∈ g.procs, q.callSites.isOk :=
  inventory_sites (Instances.native ran).workers (WorkerLookup.specialized ran)

theorem selected {p : Checked} (library : Library) (ran : p.specializeRoots roots imageLayout = .ok (g,named)) :
    Materialized g :=
  fun q m => ⟨ViveProofs.Typing.Producer.Images.specialized_monomorphic library ran q m,sites ran q m⟩

theorem workers (lib : Library) (b : NativeWorkers.Basis p roots grants pub w g prov) :
    Materialized w.graph := by
  rw [b.renamed]
  exact (selected lib b.selected).renamed _

theorem basis (b : NativeWorkers.Basis p roots grants pub w g prov) :
    Workers.prepare p roots grants pub = .ok w := by
  obtain ⟨foreign,native⟩ := (Exports.authorized_iff _ _).mp b.authorized
  unfold Workers.prepare
  simp only [b.selected,foreign,native,b.decisions,bind,Except.bind,←b.indexed,←b.renamed,←b.lookup]
  rfl

end ViveProofs.Packages.Preparation
