-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Supply
import Vive.Core.Reference.Library.Collection.Linked.Insert

/-! Joining the new node to its two neighbors preserves the
    complete managed arena, including the unused suffix and
    the next head of the free chain. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Owned
variable (x : Owned) (l r : List Node) (v : Value)
def placed :=
  (x.arena.insert (last l) (x.node v) (first r)).directory x.high x.spare
def nodes := l++x.node v::r
variable {x l r}
theorem entries (e : x.items=l++r) (h : x.enough) :
    (x.placed l r v).Represents (x.nodes l r v) := by
  have list := x.managed.active
  have size := x.order h
  rw [e] at list size
  exact (Arena.addition list (x.vacant h) (x.fits h) (by simp at size ⊢; omega)).directory _ _
theorem vacancies (e : x.items=l++r) (h : x.enough) : (x.placed l r v).pool x.remainder := by
  have live := x.managed.active.chain; rw [e] at live
  obtain ⟨left,right⟩ := (Arena.join _ _).mp live
  have keep := x.pool
  have a := Arena.pool_connect keep (Arena.last_away left keep) x.new_
  have b := Arena.pool_connect a x.new_ (Arena.first_away right keep)
  exact Arena.pool_directory (Arena.pool_set b (x.vacant h).valid.1 x.new_ _) _ _
theorem positions (e : x.items=l++r) : below x.high.toNat (ids (x.nodes l r v) ++ x.remainder) := by
  have sizes := x.ceiling
  rw [e] at sizes
  intro k g
  by_cases h : k=x.handle
  · rw [h]; exact x.latest
  · apply sizes
    simpa [nodes,node,h,ids] using g
@[simp] theorem data (x : Owned) (l r : List Node) (v : Value) :
    (x.placed l r v).rows=x.arena.rows.set! (slot x.handle) (some v) := by
  simp [placed,Arena.directory,node]
theorem unused (h : x.enough) : (x.placed l r v).unused := by
  have nz : x.handle.toNat ≠ 0 := fun p => (x.vacant h).valid.1 (UInt64.toNat_inj.mp p)
  have prev := x.upper
  have newest := x.latest
  intro i p q
  change x.high.toNat≤i at p
  simp only [Arena.cap,data] at q
  have fit : i<x.arena.cap := by simpa [Arena.cap] using q
  have diff : slot x.handle≠i := by unfold slot; omega
  simpa [diff] using x.managed.unused i (by omega) fit
theorem manages (eq : x.items=l++r) (h : x.enough) :
    (x.placed l r v).Managed (x.nodes l r v) x.remainder := by
  have size := x.high_count
  rw [eq] at size
  have cap : (x.placed l r v).cap=x.arena.cap := by simp [Arena.cap]
  have links : (x.placed l r v).links.size=x.arena.links.size := by
    unfold placed Arena.directory; rw [Arena.size]
  refine ⟨entries v eq h,rfl,vacancies v eq h,x.unique,?_,positions v eq,cap.symm ▸ x.managed.capacity,?_,?_,unused v h⟩
  · change x.high.toNat=_; rw [size]; simp [nodes]; omega
  · rw [cap]; exact x.capacity h
  · rw [cap,links]; exact x.managed.extents
def insert (x : Owned) (l r : List Node) (v : Value) (eq : x.items=l++r) (h : x.enough) : Owned :=
  ⟨{x.toState with arena:=x.placed l r v},x.nodes l r v,x.remainder,manages v eq h⟩
end Owned
end Linked

end Vive.Core.Reference.Library.Collection
