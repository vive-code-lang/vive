-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Feedback.Cache
import Vive.Core.Optimize.BitDemand.Proposals
import ViveProofs.Packages.Enumeration

namespace ViveProofs.Optimization.WordFacts.Feedback
open Vive.Core SSA SSA.WordFacts

open Packages (table_iff)
abbrev Unique (g : Checked) := (g.procs.map (·.decl.name)).Nodup
variable {g : Checked} {p q : CheckedProc}

private theorem lookup (names : Unique g) (mem : q ∈ g.procs) :
    (Std.HashMap.ofList (g.procs.map (fun p => (p.decl.name,p))))[q.decl.name]? = some q := by
  apply (table_iff ?_).mpr
  · exact List.mem_map_of_mem mem
  · simpa [List.map_map,Function.comp_def] using names

theorem identical (names : Unique g) (l : p ∈ g.procs) (r : q ∈ g.procs) (same : p.decl.name = q.decl.name) : p = q := by
  have h := lookup names l
  rw [same,lookup names r] at h
  exact (Option.some.inj h).symm

private theorem wide (names : Unique g) : ((g.procs.filter BitDemand.hasWide).map (·.decl.name)).Nodup := by
  change (g.procs.map _).Nodup at names
  rw [List.Nodup,List.pairwise_map] at names ⊢
  exact List.Pairwise.filter _ names

theorem localPlan (names : Unique g) (mem : p ∈ g.procs)
    (hit : (BitDemand.batch (g.procs.filter BitDemand.hasWide) seeds)[p.decl.name]? = some v) :
    v = BitDemand.analyze p (seeds p.decl.name) := by
  unfold BitDemand.batch at hit
  have key := (table_iff (by simpa [List.map_map,Function.comp_def] using wide names)).mp hit
  obtain ⟨q,ok,eq⟩ := List.mem_map.mp key
  obtain ⟨label,value⟩ := Prod.mk.inj eq
  cases identical names (List.mem_filter.mp ok).1 mem label
  exact value.symm

theorem candidate (names : Unique g) (mem : p ∈ g.procs) (eligible : p.decl.nativeLeaf.isNone) :
    (BitDemand.candidates g).get! p.decl.name = p := by
  let pick (p : CheckedProc) := if p.decl.nativeLeaf.isNone then some (p.decl.name,p) else none
  have rows : ((g.procs.filterMap pick).map Prod.fst).Nodup := by
    have h := names
    change (g.procs.map _).Nodup at h
    rw [List.Nodup,List.pairwise_map] at h ⊢
    refine List.Pairwise.filterMap _ ?_ h
    intro a b ne u l v r
    unfold pick at l r
    split at l <;> split at r <;> simp_all
    rw [←l,←r]
    exact ne
  have hit : (BitDemand.candidates g)[p.decl.name]? = some p :=
    (table_iff rows).mpr (List.mem_filterMap.mpr ⟨p,mem,by simp [pick,eligible]⟩)
  simp [getElem!_def,hit]

end ViveProofs.Optimization.WordFacts.Feedback
