-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Seed
import ViveProofs.Libraries.BTree.Vacancy.Allocation

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference
open Vacancy
open Resident.Stable (Indices)
open Resident.Stable.Scratch (size_fresh)

/-- Fresh or emptied storage starts with no holes. If it has a
    root, only the root page belongs to the new tree. -/
theorem storage (a : Storage) (key : StructuralKeys.Plan) (links : a.slots.cells.size≤a.links.size)
    (room : a.allocated=true → 20*(a.slots.cells.size/4+3)≤a.nodes.size)
    (zero : a.allocated=false → a.slots.cells.size=0) : Available (a.model key) := by
  let v := a.model key
  have empty : v.n=0 := rfl
  have ready : SlotsReady v [] :=
    ⟨links,Nat.zero_le _,rfl,by omega,.nil,by simp,rfl,.nil⟩
  change Available v
  refine ⟨⟨[],ready⟩,?_⟩
  cases flag : a.allocated
  · have outside (i : Nat) : v.nodes.map i=0 := by
      have length : v.nodes.table.size=0 := a.unused flag
      simp [Indices.map,Resident.Stable.index,Array.getElem?_eq_none (by omega : v.nodes.table.size ≤ i)]
    exact .inl ⟨by simp [v,Storage.model,Vacancy.root,flag],zero flag,by simp [v,Storage.model,Vacancy.top,flag],
      rfl,outside 20,outside 30⟩
  have root : v.root=20 := by simp [v,Storage.model,Vacancy.root,flag]
  have top : v.topNode=40 := by simp [v,Storage.model,Vacancy.top,flag]
  obtain ⟨_,count,marker⟩ := a.rooted flag
  exact .inr ⟨_,_,_,Grow.seed root top rfl empty (room flag) count marker⟩

theorem allocation (m : Memory) (n : Nat) (fit : n<UInt64.size) (ok : Words.fits n) (key : StructuralKeys.Plan) :
    Available ((Allocation.model m n fit ok).model key) := by
  let a := Allocation.model m n fit ok
  have size : a.slots.cells.size=n := Array.size_replicate
  have links : a.links.size=n := size_fresh
  have words : a.nodes.size=Words.words n := size_fresh
  refine storage a key (by omega) ?_ ?_
  · intro on
    have pos : n≠0 := by simpa [a,Allocation.model,Allocation.active] using on
    rw [size,words,Words.words,if_neg pos,Words.regions]
    omega
  intro off
  rw [size]
  simpa [a,Allocation.model,Allocation.active] using off

theorem initial (h : Allocation.Receipt pol m n true out) (fit : n<UInt64.size) (key : StructuralKeys.Plan) :
    ∃ v : Arena, v.object=Allocation.image m n ∧ v.projection=key ∧ v.n=0 ∧ v.cells.size=n ∧ Available v := by
  let ok := (h.success.mp rfl).1
  exact ⟨(Allocation.model m n fit ok).model key,rfl,rfl,rfl,Array.size_replicate,allocation m n fit ok key⟩

end ViveProofs.Libraries.BTree.Insert
