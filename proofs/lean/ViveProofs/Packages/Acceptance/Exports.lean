-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Acceptance.Recipes

namespace ViveProofs.Packages.Acceptance
open Vive.Core Vive.Compiler.Package
open Units (Row label Compatible)
variable {l : Placement} {es : List Export} {o : RecipeOptions}

/-- The public labels must be distinct and must leave the names of
    the selected internal workers available. -/
def Fresh (workers hosts : List String) := hosts.Nodup ∧ ∀ n ∈ hosts, n ∉ workers

def Symbols (l : Placement) (es : List Export) := Fresh l.entries ((l.hosts es).map Export.symbol)

private theorem labels {f : α → Result Row} {key : α → String} {xs : List α}
    (shape : ∀ x r, f x = .ok r → label r = key x) (ran : xs.mapM f = .ok ys) : ys.map label = xs.map key := by
  induction xs generalizing ys with
  | nil => cases ran; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨r,first,more⟩ := Result.bind_ok ran
    obtain ⟨rest,next,rc⟩ := Result.bind_ok more
    cases rc
    simp only [List.map_cons,shape _ _ first,ih next]

private theorem worker_labels (ran : l.entries.mapM (buildWorker l o) = .ok ws) : ws.map label = l.entries := by
  have same := labels (key := id) (by
    intro x ⟨r,u⟩ hit
    obtain ⟨_,h⟩ := WorkerRecipe.built hit
    exact h.symbol) ran
  simpa only [List.map_id] using same

private theorem host_labels (ran : (l.hosts es).mapM (buildHost l o) = .ok hs) :
    hs.map label = (l.hosts es).map Export.symbol := by
  apply labels _ ran
  intro e ⟨r,u⟩ hit
  exact (HostRecipe.built hit).symbol

private theorem compatible {ws hs : List Row} (private_ : ∀ w ∈ ws, w.1.host = false)
    (fresh : Fresh (ws.map label) (hs.map label)) : (ws++hs).Pairwise Compatible := by
  obtain ⟨nd,apart⟩ := fresh
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j _ hj _ use_
    rw [private_ _ (List.getElem_mem hj)] at use_; cases use_
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt _
    exact Ne.symm (List.pairwise_iff_getElem.mp (List.pairwise_map.mp nd) i j hi hj lt)
  · intro a ha b hb _ same
    exact apart (label b) (List.mem_map.mpr ⟨_,hb,rfl⟩) (List.mem_map.mpr ⟨_,ha,same.symm⟩)

theorem symbols_iff (workers : l.entries.mapM (buildWorker l o) = .ok ws)
    (hosts : (l.hosts es).mapM (buildHost l o) = .ok hs) :
    (ws++hs).Pairwise Compatible ↔ Symbols l es := by
  unfold Symbols
  rw [←worker_labels workers,←host_labels hosts]
  constructor
  · intro ok
    have prod : Products.Produced l es o ws hs := ⟨workers,hosts,ok⟩
    refine ⟨prod.distinct,?_⟩
    intro n a b
    obtain ⟨⟨r,u⟩,p,rfl⟩ := List.mem_map.mp a
    obtain ⟨⟨s,v⟩,q,eq⟩ := List.mem_map.mp b
    exact prod.separate q p eq.symm
  · apply compatible
    intro ⟨w,u⟩ mem
    obtain ⟨_,_,ok⟩ := (mapM_iff workers).mp mem
    obtain ⟨_,cert⟩ := WorkerRecipe.built ok
    exact cert.internal

def Ready (l : Placement) (es : List Export) (o : RecipeOptions) :=
  (∀ n ∈ l.entries, Worker l o n) ∧ (∀ e ∈ l.hosts es, Host l o e) ∧ Symbols l es

theorem accepts : (∃ out, l.link es o = .ok out) ↔ Ready l es o := by
  rw [Products.accepted]
  constructor
  · rintro ⟨ws,hs,h⟩
    exact ⟨fun _ m => worker_iff.mp (mapM_exists.mp ⟨ws,h.workers⟩ _ m),
      fun _ m => host_iff.mp (mapM_exists.mp ⟨hs,h.hosts⟩ _ m),(symbols_iff h.workers h.hosts).mp h.compatible⟩
  · rintro ⟨internal,public_,names⟩
    obtain ⟨ws,made⟩ := mapM_exists.mpr (fun n m => worker_iff.mpr (internal n m))
    obtain ⟨hs,built⟩ := mapM_exists.mpr (fun e m => host_iff.mpr (public_ e m))
    exact ⟨ws,hs,made,built,(symbols_iff made built).mpr names⟩

end ViveProofs.Packages.Acceptance
