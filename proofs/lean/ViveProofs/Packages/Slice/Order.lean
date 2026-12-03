-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Slice.Products

/-! Reloading the previous boundary names in a different order can
    reorder output units. Membership determines their contents. -/
namespace ViveProofs.Packages.Slice
open Vive.Core Vive.Compiler.Package
open ViveProofs.Packages.Units (Row)

variable {l r : Placement} {s : Selection} {o : RecipeOptions} {out : LinkPlan} {ws hs : List Row}

structure Reordered (l r : Placement) : Prop where
  workers : r.workers = l.workers
  convention : r.convention = l.convention
  dependencies : r.dependencies = l.dependencies
  closed : r.closed = l.closed
  mask : r.mask = l.mask
  boundaries : ∀ n, r.boundaries.contains n = l.boundaries.contains n
  entries : Equivalent r.entries l.entries
  prices : r.prices = l.prices
  nodes : r.nodes = l.nodes
  facts : r.facts = l.facts

theorem reorder (h : Layout.Derived l p es trust summaries objects archive closed none) (order : Equivalent s.boundaries l.entries) :
    Reordered (trim l s.selected) (remask l s) := by
  have valid := active h order
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun n => ?_,fun n => ?_,rfl,rfl,rfl⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [remask,trim,valid,Std.HashSet.contains_ofList,List.contains_iff_mem,order n,←Std.HashSet.mem_iff_contains]
    rw [h.selected,h.boundary]
    simp [Layout.Requested]
  · simp only [remask,trim,valid,List.mem_filter,order n]

namespace Reordered
variable (h : Reordered l r)
include h

theorem copies : r.copies = l.copies := by
  funext opt n
  unfold Placement.copies
  rw [h.workers,h.dependencies,h.prices,loopBodies_congr h.boundaries]

theorem part : r.part = l.part := by
  funext options cp member n
  unfold Placement.part
  rw [h.workers,h.dependencies,h.facts,h.boundaries]

theorem worker : buildWorker r o = buildWorker l o := by
  funext n
  unfold buildWorker Placement.gather
  rw [h.copies,h.part,h.workers,h.convention]

theorem wrapper : buildWrapper r o = buildWrapper l o := by
  have inline : r.inlineBodies = l.inlineBodies := by
    funext e
    unfold Placement.inlineBodies Placement.headerBody
    simp only [h.workers,h.dependencies,h.closed,h.convention]
  funext e
  unfold buildWrapper
  simp only [inline,h.workers,h.convention,h.facts,h.boundaries]

theorem host : buildHost r o = buildHost l o := by
  funext e
  unfold buildHost Placement.hostDefinition
  simp only [h.worker,h.wrapper,h.workers,h.convention,h.boundaries]

theorem hosts : r.hosts es = l.hosts es := by unfold Placement.hosts; rw [h.mask]

end Reordered

theorem Equivalent.map {xs ys : List α} (h : Equivalent xs ys) (f : α → β) : Equivalent (xs.map f) (ys.map f) := by
  intro a
  simp only [List.mem_map,show ∀ x, x ∈ xs ↔ x ∈ ys from h]

theorem equivalent_rows {f : α → Result β} (h : Equivalent xs ys) (old : ys.mapM f = .ok rows) :
    ∃ next, xs.mapM f = .ok next ∧ Equivalent next rows := by
  have each := mapM_exists.mp ⟨_,old⟩
  obtain ⟨next,made⟩ := mapM_exists.mpr (fun n hit => each n ((h n).mp hit))
  refine ⟨next,made,fun n => ?_⟩
  rw [mapM_iff old,mapM_iff made]
  simp only [show ∀ x, x ∈ xs ↔ x ∈ ys from h]

theorem Reordered.produced (h : Reordered l r) (whole : Products.Produced l es o ws hs) :
    ∃ next, Products.Produced r es o next hs ∧ Equivalent next ws := by
  obtain ⟨next,made,same⟩ := equivalent_rows h.entries whole.workers
  rw [←h.worker] at made
  have pub : (r.hosts es).mapM (buildHost r o) = .ok hs := by rw [h.hosts,h.host]; exact whole.hosts
  refine ⟨next,⟨made,pub,?_⟩,same⟩
  obtain ⟨_,valid,cross⟩ := List.pairwise_append.mp whole.compatible
  refine List.pairwise_append.mpr ⟨?_,valid,fun a m => cross a ((same a).mp m)⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j _ hj _ public_
  obtain ⟨_,_,_,cert⟩ := whole.worker ((same _).mp (List.getElem_mem hj))
  have private_ : next[j].1.host = false := cert.internal
  exact Bool.noConfusion (private_.symm.trans public_)

structure Agreement (l r : LinkPlan) : Prop where
  units : Equivalent r.units l.units
  uses : Equivalent r.uses l.uses
  facts : Equivalent r.facts l.facts
  nodes : r.nodes = l.nodes
  reads : r.reads = l.reads
  bankRoots : r.bankRoots = l.bankRoots
  specialized : r.specialized = l.specialized

theorem Reordered.assemble (h : Reordered l r) (old : l.link es o = .ok out) : ∃ next, r.link es o = .ok next ∧ Agreement out next := by
  obtain ⟨ws,hs,full⟩ := Products.linked old
  obtain ⟨current,plan,keys⟩ := h.produced full.toProduced
  have rows : Equivalent (current ++ hs).reverse (ws ++ hs).reverse := by
    intro x
    simp only [List.mem_reverse,List.mem_append,keys x]
  have facts := Equivalent.map h.entries (fun n => (n,l.facts.read n))
  refine ⟨_,Slice.produced plan,?_⟩
  rw [result_eq full]
  exact ⟨rows.map _,rows.map _,by simpa only [result,h.facts] using facts,h.nodes,
    by simp only [result,h.workers],by simp only [result,h.convention],by simp only [result,h.workers]⟩

end ViveProofs.Packages.Slice
