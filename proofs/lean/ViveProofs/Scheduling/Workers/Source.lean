-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Source.Plan
import ViveProofs.Scheduling.Workers.Source.Permissions
import ViveProofs.Scheduling.Workers.Frontend
import ViveProofs.Effects.Link.Graph

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open ViveProofs.Surface.Rewrite
open Effects (Expanded)
open Effects.Link (Published Renaming engine engine_sites)

namespace Source

theorem Origin.site (h : Origin p x y) (sites : Sites p) : x.call.site = y.call.site := by
  obtain ⟨_,_,_,a,b,head⟩ := h.call
  rw [a,b]; exact sites _ _ head

theorem Origin.target (h : Origin p x y) (sites : Sites p) :
    Scope.Windows.Target f x.call n ↔ Scope.Windows.Target f y.call n := by
  unfold Scope.Windows.Target
  rw [h.site sites]

theorem Plans.launches (h : Plans p x y) (sites : Sites p) : Launches m f x edit ↔ Launches m f y edit := by
  apply Paired.forall_iff
  refine h.workers.adapt fun _ _ _ pair => ?_
  simp only [pair.target sites]

theorem Origin.captures (h : Origin p x y) (sites : Sites p) : captures env f x.call = captures env f y.call := by
  obtain ⟨_,_,_,a,b,head⟩ := h.call
  simp only [a,b,Concurrency.captures,typeAt,Expr.site,sites _ _ head]

theorem Plans.readers (h : Plans p x y) (sites : Sites p) : ReadPolicy env f x.workers ↔ ReadPolicy env f y.workers := by
  rw [← check_views_iff env f default,← check_views_iff env f default]
  unfold checkViews
  rw [h.workers.mapM_eq (fun _ _ pair => pair.captures sites)]

/-- The plans before and after the exact resolver of the source unit. -/
def Linked (g : ModuleGraph) (provider : Option Provider.Catalog) (opts : Frontend.Options)
    (u : UnitSource) (f : FunctionDecl) (x y : Concurrency.Scope) :=
  ∃ units, Expanded g provider opts units ∧ Plans (observed (engine {g with modules := units} u f)) x y

theorem original (h : Renaming g provider opts u f xs ys) (parsed : Scope.Parsed group ys plan) :
    ∃ raw, Scope.Parsed group xs raw ∧ Linked g provider opts u f raw plan := by
  obtain ⟨units,run,rel⟩ := h
  obtain ⟨raw,source,pair⟩ := authored_plan rel parsed
  exact ⟨raw,source,units,run,pair⟩

theorem linked (h : Renaming g provider opts u f xs ys) (src : Scope.Parsed group xs before)
    (dst : Scope.Parsed group ys after) : Linked g provider opts u f before after := by
  obtain ⟨raw,parsed,rel⟩ := original h dst
  have eq := (Scope.scope_iff (path := u.path)).mpr src
  cases Except.ok.inj (eq.symm.trans (Scope.scope_iff.mpr parsed))
  exact rel

theorem Linked.partition (h : Linked g provider opts u f x y) : partition? x = partition? y := by
  obtain ⟨_,_,pair⟩ := h
  exact pair.partition

theorem Linked.tail (h : Linked g provider opts u f x y) : Renaming g provider opts u f x.tail y.tail := by
  obtain ⟨units,run,pair⟩ := h
  exact ⟨units,run,pair.tail⟩

end Source

/-- The workers at one authored task site, interpreted through the
    returned function's expression table and the checked module index. -/
structure Authorized (m : CheckedModule) (f : CheckedFunction) (plan : Concurrency.Scope) (edit : Bool) : Prop where
  mode : (partition? plan).isSome → edit = true
  workers : Launches m f plan edit
  captures : partition? plan = none → ReadPolicy m.types f plan.workers
  tail : Body m.types f (if (partition? plan).isSome then .editable else .readonly) plan.tail

theorem authored_workers (ok : Frontend.admit graph provider opts = .ok front)
    (published : Published graph provider opts u d src front.checked row fn)
    (body : src.body = .statements xs) (site : Scope.Within xs group raw) :
    ∃ plan edit, Scope.Parsed group raw plan ∧ Authorized front.checked row plan edit := by
  obtain ⟨_,mapped,checked,hit,rel⟩ := source_group published body site
  obtain ⟨plan,edit,parsed,mode,workers⟩ := frontend_workers ok published.member checked hit
  obtain ⟨original,source,units,_,pair⟩ := Source.original rel parsed
  have sites := engine_sites {graph with modules := units} u src
  refine ⟨original,edit,source,fun h => mode (pair.partition ▸ h),(pair.launches sites).mpr workers,?_,?_⟩
  · intro reads
    exact (pair.readers sites).mpr (frontend_captures ok published.member checked hit parsed (pair.partition ▸ reads))
  · rw [pair.partition,Source.body pair.tail sites]
    exact frontend_tail ok published.member checked hit parsed

/-- For a non-template source procedure in a restored graph, the
    ordinary frontend has a checked row authorizing every lexical
    task scope in its original statement body. -/
theorem restored_workers (read : ModuleGraph.restore c docs = .ok g)
    (ok : Frontend.admit g provider opts = .ok front) (ordinary : front.operations = none)
    (member : u ∈ g.modules) (mem : d ∈ u.parsed.declarations) (value : d.value = .function src)
    (closed : src.typeParameters.isEmpty) (body : src.body = .statements xs) :
    ∃ row fn, Published g provider opts u d src front.checked row fn ∧
      ∀ group raw, Scope.Within xs group raw → ∃ plan edit, Scope.Parsed group raw plan ∧ Authorized front.checked row plan edit := by
  obtain ⟨row,fn,pub,_⟩ := (Effects.Link.restored_graph_names read).effects ok ordinary member mem value closed
  exact ⟨row,fn,pub,fun _ _ site => authored_workers ok pub body site⟩

end ViveProofs.Scheduling.Workers
