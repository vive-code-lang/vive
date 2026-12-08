-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.HostRecipe
import ViveProofs.Packages.Units

/-! Production of the units, facts and incremental read sets of a link.
    Both selected workers and requested hosts have a corresponding unit. -/
namespace ViveProofs.Packages.Products
open Vive.Core Vive.Compiler.Package
open ViveProofs.Packages.Units (Row Compatible)

variable {l : Placement} {es : List Export} {o : RecipeOptions} {out : LinkPlan} {ws hs : List Row}

structure Produced (l : Placement) (es : List Export) (o : RecipeOptions) (ws hs : List Row) : Prop where
  workers : l.entries.mapM (buildWorker l o) = .ok ws
  hosts : (l.hosts es).mapM (buildHost l o) = .ok hs
  compatible : (ws ++ hs).Pairwise Compatible

structure Assembled (l : Placement) (es : List Export) (o : RecipeOptions) (out : LinkPlan)
    (ws hs : List Row) : Prop extends Produced l es o ws hs where
  recipes : out.units = (ws ++ hs).reverse.map Prod.fst
  uses : out.uses = (ws ++ hs).reverse.map Units.uses
  sources : out.reads = l.workers.reads
  nodes : out.nodes = l.nodes
  boundaries : out.facts = l.entries.map fun n => (n,l.facts.read n)
  specialized : out.specialized = !l.workers.named.isEmpty
  banks : out.bankRoots = l.convention.bankRoots
  single : out.singleUses = l.singleUses.names

theorem linked (ran : l.link es o = .ok out) : ∃ ws hs, Assembled l es o out ws hs := by
  obtain ⟨initial,work,more⟩ := Result.bind_ok ran
  obtain ⟨done,host,product⟩ := Result.bind_ok more
  obtain ⟨ws,w,history⟩ := Units.emitted Units.empty work
  obtain ⟨hs,h,assembled⟩ := Units.emitted history host
  cases product
  exact ⟨ws,hs,⟨w,h,assembled.compatible⟩,assembled.recipes,assembled.used,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The linker accepts exactly those successful requests whose host
    symbols are distinct from the workers and from earlier host symbols. -/
theorem accepted : (∃ out, l.link es o = .ok out) ↔ ∃ ws hs, Produced l es o ws hs := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨ws,hs,h⟩ := linked hit
    exact ⟨ws,hs,h.toProduced⟩
  · rintro ⟨ws,hs,h⟩
    obtain ⟨_,w,initial⟩ := Units.emit Units.empty h.workers (List.pairwise_append.mp h.compatible).1
    obtain ⟨_,e,_⟩ := Units.emit initial h.hosts h.compatible
    unfold Placement.link Placement.builders
    simp only [w,bind,Except.bind,e]
    exact ⟨_,rfl⟩

namespace Produced
variable (h : Produced l es o ws hs)
include h

theorem worker (hit : (r,u) ∈ ws) : ∃ n ∈ l.entries, ∃ order, WorkerRecipe.Certificate l o n r u order := by
  obtain ⟨n,mem,ok⟩ := (mapM_iff h.workers).mp hit
  exact ⟨n,mem,WorkerRecipe.built ok⟩

theorem host (hit : (r,u) ∈ hs) : ∃ e ∈ l.hosts es, HostRecipe.Certificate l o e r u := by
  obtain ⟨e,mem,ok⟩ := (mapM_iff h.hosts).mp hit
  exact ⟨e,mem,HostRecipe.built ok⟩

theorem included (mem : n ∈ l.entries) :
    ∃ r u, (r,u) ∈ ws ∧ ∃ order, WorkerRecipe.Certificate l o n r u order := by
  obtain ⟨⟨r,u⟩,hit⟩ := mapM_exists.mp ⟨_,h.workers⟩ _ mem
  exact ⟨r,u,(mapM_iff h.workers).mpr ⟨n,mem,hit⟩,WorkerRecipe.built hit⟩

theorem exported (mem : e ∈ l.hosts es) : ∃ r u, (r,u) ∈ hs ∧ HostRecipe.Certificate l o e r u := by
  obtain ⟨⟨r,u⟩,hit⟩ := mapM_exists.mp ⟨_,h.hosts⟩ _ mem
  exact ⟨r,u,(mapM_iff h.hosts).mpr ⟨e,mem,hit⟩,HostRecipe.built hit⟩

theorem separate (m : (r,u) ∈ ws) (k : (s,v) ∈ hs) : s.symbol ≠ r.symbol := by
  obtain ⟨_,_,host⟩ := h.host k
  exact (List.pairwise_append.mp h.compatible).2.2 _ m _ k host.host

theorem distinct : (hs.map Units.label).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have keys := List.pairwise_iff_getElem.mp (List.pairwise_append.mp h.compatible).2.1 i j hi hj lt
  obtain ⟨_,_,host⟩ := h.host (List.getElem_mem hj)
  exact Ne.symm (keys host.host)

end Produced

def Included (out : LinkPlan) (r : Recipe) (u : UnitReads) := r ∈ out.units ∧ (r.symbol,u) ∈ out.uses

namespace Assembled
variable (h : Assembled l es o out ws hs)
include h

theorem names : out.units.map Recipe.symbol = out.uses.map Prod.fst := by
  simp only [h.recipes,h.uses,List.map_map]
  rfl

theorem items : r ∈ out.units ↔ ∃ u, (r,u) ∈ ws ∨ (r,u) ∈ hs := by
  rw [h.recipes]
  simp only [List.mem_map,List.mem_reverse,List.mem_append]
  constructor
  · rintro ⟨⟨r',u⟩,hit,rfl⟩
    exact ⟨u,hit⟩
  · rintro ⟨u,hit⟩
    exact ⟨(r,u),hit,rfl⟩

theorem contains (hit : (r,u) ∈ ws ∨ (r,u) ∈ hs) : Included out r u := by
  refine ⟨h.items.mpr ⟨u,hit⟩,?_⟩
  rw [h.uses]
  exact List.mem_map.mpr ⟨(r,u),List.mem_reverse.mpr (List.mem_append.mpr hit),rfl⟩

theorem internal (hit : r ∈ out.units) (worker : r.host = false) :
    r.symbol ∈ l.entries ∧ ∃ u order, Included out r u ∧ WorkerRecipe.Certificate l o r.symbol r u order := by
  obtain ⟨u,m|m⟩ := h.items.mp hit
  · obtain ⟨n,mem,order,cert⟩ := h.toProduced.worker m
    rw [cert.symbol]
    exact ⟨mem,u,order,h.contains (.inl m),cert⟩
  · obtain ⟨_,_,host⟩ := h.toProduced.host m
    rw [host.host] at worker; cases worker

theorem publicEntry (hit : r ∈ out.units) (host : r.host) :
    ∃ e ∈ l.hosts es, ∃ u, Included out r u ∧ HostRecipe.Certificate l o e r u := by
  obtain ⟨u,m|m⟩ := h.items.mp hit
  · obtain ⟨_,_,_,inner⟩ := h.toProduced.worker m
    rw [inner.internal] at host; cases host
  · obtain ⟨e,mem,cert⟩ := h.toProduced.host m
    exact ⟨e,mem,u,h.contains (.inr m),cert⟩

theorem worker (mem : n ∈ l.entries) :
    ∃ r u order, Included out r u ∧ WorkerRecipe.Certificate l o n r u order := by
  obtain ⟨r,u,m,order,c⟩ := h.toProduced.included mem
  exact ⟨r,u,order,h.contains (.inl m),c⟩

theorem host (mem : e ∈ l.hosts es) : ∃ r u, Included out r u ∧ HostRecipe.Certificate l o e r u := by
  obtain ⟨r,u,m,c⟩ := h.toProduced.exported mem
  exact ⟨r,u,h.contains (.inr m),c⟩

theorem fact : (n,b) ∈ out.facts ↔ n ∈ l.entries ∧ l.facts.read n = b := by
  simp [h.boundaries,and_left_comm]

end Assembled

end ViveProofs.Packages.Products
