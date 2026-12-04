-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Capture
import ViveProofs.Effects.Package.Preparation
import ViveProofs.Inference.Package.Workers.Linked

/-! A declaration added before the local source files comes from
    a checked external numeric definition. Nominal supplements use
    labels absent from the entire authored source array. -/
namespace ViveProofs.Effects.Package
open Vive.Surface Vive.Surface.Package
open Inference.Package (archive_scheme)
open Inference.Package.Workers (local_iff load_iff entry_iff linked_iff)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem Manifest.Captured.dependency (c : Manifest.Captured o pkg ordinary specs docs trace i) (known : Known i.scope m)
    (outside : m.origin ∉ i.localModules) : Manifest.Archived docs m := by
  have away (src : Interface) (mem : src ∈ trace.registry.modules) : src.origin ≠ m.origin := by
    obtain ⟨u,seen,closed⟩ := c.batch.modules.mem_left mem
    exact fun eq => outside ((local_iff ..).mpr ⟨u,seen,closed.origin.trans eq⟩)
  unfold Known at known
  rw [c.batch.external away] at known
  rcases c.known known with ⟨_,mem,eq⟩|archived
  · exact (away _ (c.incoming mem) (congrArg Interface.origin eq)).elim
  exact archived

namespace Claims

def RequiredUnit (u : ParsedModule) := ∃ d fn xs, u.declarations = #[d] ∧ d.value = .function fn ∧ fn.body = .statements xs

theorem required_unit (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (pass : RequiredUnits.load i.scope i.localModules i.occupied = .ok req) (hit : (p,u) ∈ req.units) : RequiredUnit u := by
  have read := (load_iff ..).mp pass
  obtain ⟨r,mem,external_,path,ok⟩ := (read.input _ _).mp hit
  obtain ⟨⟨k,owner⟩,scheme⟩ := (entry_iff ..).mp mem
  rw [cap.exported.1.origin k r.owner owner] at owner
  obtain ⟨j,_,decoded⟩ := cap.dependency owner external_
  obtain ⟨_,_,d,name,checked⟩ := archive_scheme decoded scheme
  rw [←name] at scheme
  obtain ⟨f,b,xs,ys,contract,src,change_,rfl⟩ := (linked_iff checked scheme _).mp ok
  exact ⟨_,_,ys,rfl,rfl,rfl⟩

theorem RequiredUnit.plain (h : RequiredUnit u) (mem : d ∈ u.declarations) : ¬ Physical.Target d k := by
  obtain ⟨a,f,xs,eq,decl,body⟩ := h
  simp [eq] at mem
  subst d
  simp [Physical.Target,decl,body]

open CheckedSources (authored supplement)

theorem source_name (h : Physical.Present src p d) : d.name.text ∈ authored src := by
  obtain ⟨m,mem,hit⟩ := h
  simp only [authored,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_flatMap,List.mem_map]
  exact ⟨(p,m),Array.mem_toList.mpr mem,d,Array.mem_toList.mpr hit,rfl⟩

theorem supplement_fresh (h : Physical.Present (supplement xs known) p d) : d.name.text ∉ known := by
  obtain ⟨m,mem,hit⟩ := h
  unfold supplement at mem
  obtain ⟨⟨q,u⟩,_,made⟩ := Array.mem_filterMap.mp mem
  dsimp only at made
  split at made <;> try contradiction
  cases made
  have no := (Array.mem_filter.mp hit).2
  simpa [Std.HashSet.mem_iff_contains] using no

theorem original (h : Physical.Present local_ origin source) (mem : Physical.Present (Preparation.augmented local_ extra) p d)
    (eq : d.name.text = source.name.text) : Physical.Present local_ p d := by
  obtain ⟨u,unit,seen⟩ := mem
  rcases Array.mem_append.mp unit with hit | added
  · exact ⟨u,hit,seen⟩
  have no := supplement_fresh (show Physical.Present _ _ _ from ⟨u,added,seen⟩)
  exact (no (eq.symm ▸ source_name h)).elim

end Claims
end ViveProofs.Effects.Package
