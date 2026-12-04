-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Storage
import ViveProofs.Packages.Records.Diagnostics
import ViveProofs.Packages.WorkerLookup
import Vive.Core.Check.Growth
import Vive.Core.KeyLower.Provenance

/-! The checker's nominal growth and uniqueness facts bound both
    storage-provider and C declaration discovery for arbitrary roots. -/
namespace ViveProofs.Packages.Records
open Vive.Core
open Typing.Nominals (Admitted Shapes finite_types parts)
open Vive.Analysis.Reachable (admits_iff_finite_solution reachableFromRoots)
variable {base : List Ty}

structure Valid (rs : List Record) : Prop where
  growth : Admitted rs
  distinct : (rs.map Record.name).Nodup

theorem checked (h : check source_ = .ok p) : Valid p.records :=
  ⟨check_nominals h,check_records_distinct h⟩

theorem rechecked {img : KeyLower.ConcreteImage} (h : img.recheck = .ok p) : Valid p.records :=
  ⟨img.recheck_nominals h,img.recheck_records_distinct h⟩

theorem selection {p : Checked} (done : p.specializeRoots ns imageLayout = .ok (g,named)) :
    (g.records = p.records ∧ named = []) ∨ Valid g.records := by
  cases ns with
  | nil => cases done; exact .inl ⟨rfl,rfl⟩
  | cons n rest =>
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    obtain ⟨reuse_,read,done⟩ := Result.bind_ok done
    cases reuse_ with
    | some image =>
      cases done
      have eq := (KeyLower.sourceGraphWith_results read).1
      have recs := congrArg Checked.records eq
      exact .inl ⟨recs,rfl⟩
    | none =>
      rcases KeyLower.lowerInstances_prune done with ⟨no,_⟩|⟨_,img,_,_,_,checked,_,prune⟩
      · contradiction
      have same := img.prune_records prune
      right
      rw [same]
      have good := rechecked checked
      exact good

theorem selected {p : Checked} (ok : Valid p.records) (done : p.specializeRoots ns imageLayout = .ok (g,named)) :
    Valid g.records := by
  rcases selection done with ⟨same,_⟩|h
  · rw [same]; exact ok
  · exact h

private theorem step (ok : Valid rs) (s : Shapes rs base types) (mem : t ∈ types) :
    ∃ ys, Storage.children rs t = .ok ys ∧ ys ⊆ types := by
  cases t
  case named n args =>
    refine ⟨_,rfl,?_⟩
    intro u hit
    obtain ⟨r,h,used⟩ := List.mem_flatMap.mp hit
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp used
    apply s.fieldsAt mem _ hf
    have lookup : (Storage.fields rs)[n]? = some r := by simpa using h
    simpa [Storage.fields,indexed_findDecl? ok.distinct,findDecl?,List.findM?_id] using lookup
  all_goals exact ⟨_,rfl,s.components _ mem⟩

theorem stored_types (ok : Valid rs) (seeds : List Ty) :
    ∃ ts, Ty.storedTypes (Storage.fields rs) seeds = .ok ts := by
  obtain ⟨rank,limit,r,h⟩ := ok.growth.ranks
  obtain ⟨types,s⟩ := finite_types r h seeds
  change ∃ ts, reachableFromRoots seeds (Storage.children rs) = .ok ts
  exact admits_iff_finite_solution.mpr ⟨types,fun _ m => s.initial m,fun _ m => step ok s m⟩

theorem pools (ok : Valid rs) (seeds : List Ty) : ∃ providers, Storage.required rs seeds = .ok providers := by
  obtain ⟨types,found⟩ := stored_types ok seeds
  unfold Storage.required StorageAllocator.required?
  unfold Storage.fields at found
  cases e : (rs.filter (·.allocator.isSome)).isEmpty <;> simp [e,guard,bind,Option.bind,pure,Except.pure,Except.bind,found]

end ViveProofs.Packages.Records
