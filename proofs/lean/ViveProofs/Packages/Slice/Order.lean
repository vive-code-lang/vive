-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Slice.Products

/-! Reloading the previous boundary names in a different order can
    reorder output units. Membership determines their contents. -/
namespace ViveProofs.Packages.Slice
open Vive.Core Vive.Compiler.Package
open ViveProofs.Packages.Units (Row)

variable {l r : Placement} {s : Selection} {o : RecipeOptions} {out : LinkPlan} {ws hs : List Row}

def Same (a b : Std.HashSet String) := ∀ n, a.contains n = b.contains n

structure Reordered (l r : Placement) : Prop where
  workers : r.workers = l.workers
  convention : r.convention = l.convention
  retained : r.retained = l.retained
  editors : r.editors = l.editors
  dependencies : r.dependencies = l.dependencies
  closed : r.closed = l.closed
  mask : r.mask = l.mask
  boundaries : Same r.boundaries l.boundaries
  frames : r.framesFor = l.framesFor
  locals : r.localRoots = l.localRoots
  headers : r.headerWorkers = l.headerWorkers
  single : r.singleUses = l.singleUses
  copies : Same r.localCopies.get l.localCopies.get
  entries : Equivalent r.entries l.entries
  prices : r.prices = l.prices
  nodes : r.nodes = l.nodes
  importSources : r.importSources = l.importSources
  facts : r.facts = l.facts
  images : r.images = l.images

theorem reorder (h : Layout.Derived l p es trust summaries objects archive closed none) (order : Equivalent s.boundaries l.entries) :
    Reordered (trim l s.selected) (remask l s) := by
  have valid := active h order
  have keys : Same (remask l s).boundaries l.boundaries := by
    intro n
    apply Bool.eq_iff_iff.mpr
    simp only [remask,valid,Std.HashSet.contains_ofList,List.contains_iff_mem,order n,←Std.HashSet.mem_iff_contains]
    rw [h.selected,h.boundary]
    simp [Layout.Requested]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,keys,rfl,rfl,rfl,rfl,fun n => ?_,fun n => ?_,rfl,rfl,rfl,rfl,rfl⟩
  · change ((copySet l (remask l s).boundaries).get).contains n = l.localCopies.get.contains n
    rw [h.localCopies]
    exact ((Std.HashSet.Equiv.of_forall_contains_eq keys).filter _).contains_eq
  · simp only [remask,trim,valid,List.mem_filter,order n]

namespace Reordered
variable (h : Reordered l r)
include h

theorem localImports (n : String) : r.localImports n = l.localImports n := by
  unfold Placement.localImports
  rw [h.locals,h.headers,h.convention]

theorem importSet (opt : Bool) (n : String) : Same (r.copies opt n).1 (l.copies opt n).1 ∧
    (r.copies opt n).2 = (l.copies opt n).2 := by
  unfold Placement.copies
  rw [h.workers,h.dependencies,h.prices,h.facts,h.images,h.localImports,h.single,funext h.copies,loopBodies_congr h.boundaries]
  split
  · exact ⟨h.copies,rfl⟩
  · exact ⟨fun _ => rfl,rfl⟩

theorem part (n : String) : r.part o (r.copies o.optimize n).1 n = l.part o (l.copies o.optimize n).1 n := by
  funext k
  unfold Placement.part Placement.partFrom Placement.definition
  rw [h.workers,h.dependencies,h.importSources,h.facts,h.boundaries k,h.localImports,h.convention,(h.importSet _ n).1 k]

private theorem reads : @Placement.literalReads r = @Placement.literalReads l := by
  unfold Placement.literalReads
  rw [h.convention,h.workers,h.facts]

private theorem rowImages : r.rowImages = l.rowImages := by
  unfold Placement.rowImages
  rw [h.images]

theorem worker : buildWorker r o = buildWorker l o := by
  funext n
  unfold buildWorker workerFrom gatherParts Placement.unitRecords Placement.initializers? Placement.catalog Placement.initializerNames
  dsimp only
  have links : r.sourceLinks = l.sourceLinks := by
    unfold Placement.sourceLinks
    rw [h.convention,h.facts]
  have uses : r.frameUses = l.frameUses := by
    unfold Placement.frameUses Placement.frameTarget? Placement.frameCaller?
    rw [h.facts,h.workers,h.retained,h.editors]
  rw [uses,h.part,(h.importSet _ n).2,h.frames,h.dependencies,h.workers,h.convention,links,h.reads,h.rowImages,h.boundaries n,h.localImports]

theorem wrapper : buildWrapper r o = buildWrapper l o := by
  have inline : r.inlineBodies = l.inlineBodies := by
    funext e
    unfold Placement.inlineBodies Placement.headerBody
    simp only [Placement.headerTargets,Placement.headerSource,Placement.headerLink,Placement.storeWorker,h.editors,h.locals,h.facts,
      h.workers,h.dependencies,h.closed,h.convention,
      show ∀ n, r.boundaries.contains n = l.boundaries.contains n from h.boundaries]
  funext e
  unfold buildWrapper Placement.unitRecords
  simp only [inline,h.reads,h.rowImages,h.frames,h.workers,h.convention,h.facts,show ∀ n, r.boundaries.contains n = l.boundaries.contains n from h.boundaries]

theorem host : buildHost r o = buildHost l o := by
  funext e
  unfold buildHost hostFrom Placement.hostDefinition
  simp only [h.worker,h.wrapper,h.workers,h.convention,show ∀ n, r.boundaries.contains n = l.boundaries.contains n from h.boundaries]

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

theorem remade (whole : Products.Produced l es o ws hs) (same : Equivalent next ws)
    (made : r.entries.mapM (buildWorker r opts) = .ok next) (pub : (r.hosts exports).mapM (buildHost r opts) = .ok hs) :
    Products.Produced r exports opts next hs := by
  refine ⟨made,pub,?_⟩
  obtain ⟨_,valid,cross⟩ := List.pairwise_append.mp whole.compatible
  refine List.pairwise_append.mpr ⟨?_,valid,fun a m => cross a ((same a).mp m)⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j _ hj _ public_
  obtain ⟨_,_,_,cert⟩ := whole.worker ((same _).mp (List.getElem_mem hj))
  have private_ : next[j].1.host = false := cert.internal
  exact Bool.noConfusion (private_.symm.trans public_)

theorem Reordered.produced (h : Reordered l r) (whole : Products.Produced l es o ws hs) :
    ∃ next, Products.Produced r es o next hs ∧ Equivalent next ws := by
  obtain ⟨next,made,same⟩ := equivalent_rows h.entries whole.workers
  rw [←h.worker] at made
  have pub : (r.hosts es).mapM (buildHost r o) = .ok hs := by rw [h.hosts,h.host]; exact whole.hosts
  exact ⟨next,remade whole same made pub,same⟩

structure Agreement (l r : LinkPlan) : Prop where
  units : Equivalent r.units l.units
  uses : Equivalent r.uses l.uses
  facts : Equivalent r.facts l.facts
  nodes : r.nodes = l.nodes
  reads : r.reads = l.reads
  bankRoots : r.bankRoots = l.bankRoots
  single : r.singleUses = l.singleUses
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
    by simp only [result,h.workers],by simp only [result,h.convention],by simp only [result,h.single],by simp only [result,h.workers]⟩

end ViveProofs.Packages.Slice
