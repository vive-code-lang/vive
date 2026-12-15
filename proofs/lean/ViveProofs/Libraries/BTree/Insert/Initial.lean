-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Seed
import ViveProofs.Libraries.BTree.Vacancy.Allocation

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference
open Vacancy
open Resident.Stable (Indices)
open Resident.Stable.Scratch (size_fresh)

theorem allocation (m : Memory) (n : Nat) (fit : n<UInt64.size) (ok : Words.fits n) (key : StructuralKeys.Plan) :
    Available ((Allocation.model m n fit ok).model key) := by
  let a := Allocation.model m n fit ok
  let v := a.model key
  have size : v.cells.size=n := Array.size_replicate
  have links : v.links.size=n := size_fresh
  have words : v.nodes.size=Words.words n := size_fresh
  have empty : v.n=0 := rfl
  have ready : SlotsReady v [] :=
    ⟨by omega,Nat.zero_le _,rfl,by omega,.nil,by simp,rfl,.nil⟩
  change Available v
  refine ⟨⟨[],ready⟩,?_⟩
  by_cases zero : n=0
  · have off : a.allocated=false := by simp [a,Allocation.model,Allocation.active,zero]
    have outside (i : Nat) : v.nodes.map i=0 := by
      have length : v.nodes.table.size=0 := a.unused off
      simp [Indices.map,Resident.Stable.index,Array.getElem?_eq_none (by omega : v.nodes.table.size ≤ i)]
    exact .inl ⟨by simp [v,Storage.model,Vacancy.root,off],by omega,by simp [v,Storage.model,Vacancy.top,off],
      rfl,outside 20,outside 30⟩
  have on : a.allocated=true := by simp [a,Allocation.model,Allocation.active,zero]
  have root : v.root=20 := by simp [v,Storage.model,Vacancy.root,on]
  have top : v.topNode=40 := by simp [v,Storage.model,Vacancy.top,on]
  obtain ⟨_,count,marker⟩ := a.rooted on
  have reserve : 20*(v.cells.size/4+3) ≤ v.nodes.size := by rw [size,words,Words.words,if_neg zero,Words.regions];omega
  exact .inr ⟨_,_,_,Grow.seed root top rfl empty reserve count marker⟩

theorem initial (h : Allocation.Receipt pol m n true out) (fit : n<UInt64.size) (key : StructuralKeys.Plan) :
    ∃ v : Arena, v.object=Allocation.image m n ∧ v.projection=key ∧ v.n=0 ∧ v.cells.size=n ∧ Available v := by
  let ok := (h.success.mp rfl).1
  exact ⟨(Allocation.model m n fit ok).model key,rfl,rfl,rfl,Array.size_replicate,allocation m n fit ok key⟩

end ViveProofs.Libraries.BTree.Insert
