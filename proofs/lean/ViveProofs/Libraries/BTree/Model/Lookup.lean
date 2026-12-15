-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Arena

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

/-- The sparse slots contain at most one binding tied with a query
    under its declared order, irrespective of any other payload. -/
structure Lookup (v : Arena) where
  needle : Value
  ready : v.projection.Ready needle
  rank : Option Nat
  exact_ : ∀ i, rank = some i ↔ i < v.n ∧ v.Tied needle i

namespace Lookup

theorem exists_ (v : Arena) (needle : Value) (ready : v.projection.Ready needle) :
    ∃ x : Lookup v, x.needle = needle := by
  by_cases found : ∃ i, i < v.n ∧ v.Tied needle i
  · obtain ⟨i,low,yes⟩ := found
    have eq (j) : some i = some j ↔ j < v.n ∧ v.Tied needle j :=
      ⟨fun h => Option.some.inj h ▸ ⟨low,yes⟩,fun ⟨ok,tie⟩ => congrArg some (v.toStore.tied_unique low ok yes tie)⟩
    exact ⟨⟨needle,ready,some i,eq⟩,rfl⟩
  · exact ⟨⟨needle,ready,none,fun i => ⟨by simp,fun h => (found ⟨i,h⟩).elim⟩⟩,rfl⟩

variable {v : Arena} (x : Lookup v)

def between (lo hi : Nat) := ∀ j, x.rank = some j → lo ≤ j ∧ j < hi

theorem all : x.between 0 v.n := fun j yes => ⟨Nat.zero_le _,((x.exact_ j).mp yes).1⟩

theorem between.empty {x : Lookup v} (active : x.between lo hi) (done : lo = hi) : x.rank = none := by
  cases found : x.rank with
  | none => rfl
  | some j => have := active j found; omega

theorem less (pos : i < v.n) (r : Rank v.order (v.key i) x.needle 0) (found : x.rank = some j) : i < j := by
  have left := ((x.exact_ _).mp found).2.2
  exact Nat.lt_of_not_ge (fun ge => r.right.mpr (v.order.trans left (v.toStore.sorted ge pos)) rfl)

theorem more (r : Rank v.order (v.key i) x.needle 2) (found : x.rank = some j) : j < i := by
  have ⟨pos,tie⟩ := (x.exact_ _).mp found
  exact Nat.lt_of_not_ge (fun ge => r.left.mpr (v.order.trans (v.toStore.sorted ge pos) tie.1) rfl)

theorem hit (pos : i < v.n) (r : Rank v.order (v.key i) x.needle 1) : x.rank = some i :=
  (x.exact_ _).mpr ⟨pos,(v.toStore.tag r).mp rfl⟩

end Lookup

end ViveProofs.Libraries.BTree
