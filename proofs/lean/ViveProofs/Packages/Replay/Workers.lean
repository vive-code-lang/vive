-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Replay.Concrete
import ViveProofs.Packages.Workers

/-! Reproduce the provider choices and canonical archive symbols using
    only the source declarations visited by the typed instance search. -/
namespace ViveProofs.Packages.Replay
open Vive.Core Vive.Compiler.Package

theorem fold_same [Monad m] {f g : β → α → m β} {xs : List α} (same : ∀ x ∈ xs, ∀ v, f v x = g v x) (start : β) :
    xs.foldlM f start = xs.foldlM g start := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at same
    simp only [List.foldlM_cons,same.1,ih same.2]

private theorem index {p : Checked} (hit : p.findProc? n = some q) : p.proceduresByName[n]! = q := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?,Typing.Contracts.indexed,hit]
  rfl

private theorem in_scope {g : Checked} {named : Names} (h : Within (Instances.inventory g named) reads) :
    Within (named.map Prod.fst) reads := by
  cases named with
  | nil => simp [Within]
  | cons _ _ => exact h

namespace Revision
variable (h : Revision p q reads)
include h

theorem site (checked : Providers.Indexed p named) (within : Within (named.map Prod.fst) reads) (m : value ∈ named) :
    providerSite p (p.methodReader named.length) p.proceduresByName symbols value =
      providerSite q (q.methodReader named.length) q.proceduresByName symbols value := by
  obtain ⟨i,name⟩ := value
  have inside : i ∈ named.map Prod.fst := List.mem_map.mpr ⟨(i,name),m,rfl⟩
  have ready := checked.covers.resolved i inside
  obtain ⟨body,xs,lookup,scan,exact_⟩ := ready.sites
  unfold providerSite Checked.methodReader
  simp only [←h.bound (within i inside),index lookup,scan,h.records]
  apply bind_same
  intro calls read
  cases Except.ok.inj read
  congr 1
  apply fold_same
  intro ask hit args
  have requested := (exact_ ask).mp hit
  obtain ⟨dst,selected⟩ := ready.2 ask requested
  have wanted := checked.covers.closed i inside dst ⟨ask,requested,selected⟩
  simp only [←h.called checked.covers within inside requested,selected,bind,Except.bind,h.bound (within dst wanted)]

theorem providers (checked : Providers.Indexed p named) (within : Within (named.map Prod.fst) reads) :
    selectedProviders p named = selectedProviders q named := by
  unfold selectedProviders
  rw [h.methods]
  split
  · rfl
  · simp only [pure_bind,Vive.Compiler.Package.Dependencies.analyzeM]
    congr 1
    apply fold_same
    intro x hit acc
    simp only [h.site checked within hit]

omit h in
private theorem known {g : Checked} {named : Names} (within : Within (Instances.inventory g named) reads)
    (m : src ∈ g.procs) (ident : NativeWorkers.Identifies named src.decl.name i) : i.name ∈ reads := by
  rcases ident with ⟨rfl,rfl⟩|old
  · exact within _ (List.mem_map.mpr ⟨src,m,rfl⟩)
  · exact in_scope within _ (List.mem_map.mpr ⟨(_, _),old,rfl⟩)

theorem assign {g : Checked} {named : Names} (unique : (named.map Prod.snd).Nodup)
    (within : Within (Instances.inventory g named) reads) (m : src ∈ g.procs) :
    (WorkerOrigins.build p named selected).resolve src = (WorkerOrigins.build q named selected).resolve src := by
  apply Option.ext
  intro a
  change (WorkerOrigins.build p named selected).resolve src = some a ↔
    (WorkerOrigins.build q named selected).resolve src = some a
  rw [NativeWorkers.assignment_iff unique,NativeWorkers.assignment_iff unique,h.records]
  constructor
  · rintro ⟨i,body,id,found,eq⟩
    exact ⟨i,body,id,(h.lookup (known within m id)).symm.trans found,eq⟩
  · rintro ⟨i,body,id,found,eq⟩
    exact ⟨i,body,id,(h.lookup (known within m id)).trans found,eq⟩

theorem assignments {g : Checked} {named : Names} (unique : (named.map Prod.snd).Nodup)
    (within : Within (Instances.inventory g named) reads) (selected : Std.HashMap String (List String)) :
    WorkerIndex.build g (WorkerOrigins.build p named selected).resolve archive =
      WorkerIndex.build g (WorkerOrigins.build q named selected).resolve archive := by
  unfold WorkerIndex.build
  simp only [List.foldl_eq_foldlM]
  apply fold_same (m := Id)
  intro x hit acc
  simp only [h.assign unique within hit]

theorem planWorkers (selected : p.specializeRoots roots = .ok (g,named)) (within : Within (Instances.inventory g named) reads) :
    Workers.prepare p roots trusted archive = Workers.prepare q roots trusted archive := by
  have index := h.assignments (archive := archive) (Instances.native selected).symbols within
  have methods := h.providers (Providers.indexed selected) (in_scope within)
  unfold Workers.prepare
  simp only [selected,h.specialized selected within,bind,Except.bind,methods,index]

theorem workers (produced : Workers.prepare p roots trusted archive = .ok w) (same : w.reads ⊆ reads) :
    Workers.prepare q roots trusted archive = .ok w := by
  obtain ⟨g,_,basis⟩ := NativeWorkers.basis produced
  have have_ : Within (Instances.inventory g w.named) reads := fun i m =>
    same (basis.reads_iff.mpr ⟨i,(basis.inventory.needed i).mp m,rfl⟩)
  rw [←h.planWorkers basis.selected have_]
  exact produced

end Revision
end ViveProofs.Packages.Replay
