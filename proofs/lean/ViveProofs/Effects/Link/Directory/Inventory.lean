-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Directory.Replaced

/-! The linker computes each unit's nominal environment inputs
    exactly from its lexical directory. This remains true after
    any number of public aliases have been materialized. -/
namespace ViveProofs.Effects.Link.Directory
open Vive.Surface
open Vive.Surface.Resolve

open Environment.Declarations (Group group groups value physical)
open ViveProofs.Surface.Rewrite (Paired)

def values (g : ModuleGraph) (u : UnitSource) : Group :=
  ⟨u.parsed.declarations.toList.filterMap (stored g u),u.parsed.declarations.toList.filterMap (word g u)⟩

def catalogue (g : ModuleGraph) := g.modules.toList.map (values g)

private theorem filters {f : α → Option γ} {v : β → Option γ} {r : α → β → Prop} {xs : Array α} {ys : Array β}
    (pairs : Paired r xs ys) (eq : ∀ a b, r a b → v b = f a) : ys.toList.filterMap v = xs.toList.filterMap f := by
  have keys := pairs.map_eq (fun a b h => (eq a b h).symm)
  have shape := congrArg (fun x : Array (Option γ) => x.toList.filterMap id) keys
  simpa [Array.toList_map,List.filterMap_map,Function.comp_def] using shape.symm

private theorem same {a b : Group} (v : a.values = b.values) (f : a.frames = b.frames) : a = b := by
  cases a; cases b; cases v; cases f; rfl

theorem declarations (ids : Distinct g) (unit : u ∈ g.modules) (info : UnitPair g u m) : group m = values g u := by
  have fields := info.declarations
  exact same (filters fields (fun _ _ h => (schema ids unit h).1)) (filters fields (fun _ _ h => (schema ids unit h).2))

theorem staged (ids : Distinct g) (r : Collect g pre) : groups pre.linked.units = catalogue g := by
  have paired := r.ordered
  unfold groups catalogue
  rw [←Array.toList_map,←Array.toList_map]
  congr 1
  apply Array.ext (by simp [paired.1])
  intro i a b
  have left : i < g.modules.size := by simpa using b
  have right : i < pre.linked.units.size := by simpa using a
  simp only [Array.getElem_map]
  exact declarations ids (Array.getElem_mem left) (paired.2 i left right)

private theorem updated (ids : Identifiers g) (q : (Names.collect g).qualifiedTypes) (build : Collect g pre)
    (done_ : Forward.Records .derived pre.all state) (unit : m ∈ pre.linked.units) :
    group (m.1, {m.2 with declarations := m.2.declarations.map (Resolve.replace root n state)}) = group m := by
  have pair : Paired SameValue m.2.declarations (m.2.declarations.map (Resolve.replace root n state)) := by
    refine ⟨by simp,?_⟩
    intro i a b
    rw [Array.getElem_map]
    exact stable ids q build done_ unit (Array.getElem_mem a)
  exact same (filters pair (fun _ _ h => h.1)) (filters pair (fun _ _ h => h.2))

theorem materialized (ids : Identifiers g) (q : (Names.collect g).qualifiedTypes) (build : Collect g pre)
    (done_ : Forward.Records .derived pre.all state) : groups (materialize root state pre.linked).units = groups pre.linked.units := by
  simp only [materialize,groups,Array.toList_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨file,m⟩ h
  exact updated ids q build done_ (Array.mem_toList.mp h)

theorem linked (ids : Identifiers g) (ok : linkGraph g provider = .ok out) : groups out.units = catalogue g := by
  cases q : (Names.collect g).qualifiedTypes with
  | false =>
    obtain ⟨pre,read,rfl⟩ := unqualified ok q
    exact staged ids.modules read
  | true =>
    obtain ⟨pre,state,build,done_,rfl⟩ := Forward.member ok q
    exact (materialized ids q build (Forward.valid done_).1).trans (staged ids.modules build)

end ViveProofs.Effects.Link.Directory
