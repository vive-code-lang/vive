-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Model
import ViveProofs.Libraries.BTree.Append.Dense
import ViveProofs.Libraries.BTree.Insert.Reuse
import ViveProofs.Libraries.BTree.Repack.Stock
import ViveProofs.Libraries.BTree.Vacancy.Init

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort
variable {v : Arena}

structure Slice (v : Arena) where
  start : Nat
  n : Nat
  last : start+n≤v.n

def side (x : Entry.Needle v) (upper : Bool) : Slice v :=
  ⟨if upper then x.place else 0,portion x upper,by have := x.cut.1;cases upper <;> simp [portion] <;> omega⟩

def moving (x : Entry.Needle v) := side x (high x)
def staying (x : Entry.Needle v) := side x (!high x)

theorem moved (x : Entry.Needle v) : (moving x).n=smaller x := (measured x).symm

theorem remains (x : Entry.Needle v) : (staying x).n=v.n-smaller x := by
  rw [measured]
  have := x.cut.1
  unfold staying side portion
  cases high x <;> simp;omega

theorem live (ready : Insert.Available v) (on : v.n≠0) : ∃ t h s, Insert.Stock v t h s := by
  rcases ready.index with blank|stock
  · exact (on blank.length).elim
  exact stock

namespace Slice

variable (x : Slice v)

theorem fit : x.n<UInt64.size := by have := x.last;have := v.fit;omega

abbrev capacity := Vacancy.Init.capacity x.n
theorem limit : x.n≤x.capacity := Nat.le_max_left _ _

def cells : Array (Option Value) :=
  Array.ofFn (fun i : Fin x.capacity => if i.val<x.n then some (v.pair (x.start+i.val)) else none)

theorem size : x.cells.size=x.capacity := Array.size_ofFn
theorem get (low : j<x.n) : x.cells[j]?=some (some (v.pair (x.start+j))) := by
  have room := Nat.lt_of_lt_of_le low x.limit
  rw [Array.getElem?_eq_getElem (by rw [x.size];exact room)];simp only [cells,Array.getElem_ofFn,if_pos low]

theorem vacant (end_ : x.n≤j) : x.cells[j]?.join=none := by
  by_cases room : j<x.capacity
  · rw [Array.getElem?_eq_getElem (by rw [x.size];exact room)];simp only [cells,Array.getElem_ofFn,if_neg (Nat.not_lt.mpr end_)];rfl
  rw [Array.getElem?_eq_none (by rw [x.size];omega)];rfl

/-- The new index is built before any pair crosses between arenas.
    Its dense addresses depend only on the final length. -/
def dense : Append.Dense :=
  { projection := v.projection
    n := x.n
    cells := x.cells
    slot := id
    key := fun i => v.key (x.start+i)
    value := fun i => v.value (x.start+i)
    width := by rw [x.size];exact Vacancy.Init.fits x.fit
    length := by rw [x.size];exact x.limit
    unique := fun _ _ _ _ eq => eq
    resident := fun _ low => x.get low
    complete := by
      intro j had
      by_cases lo : j<x.n
      · exact ⟨j,lo,rfl⟩
      rw [x.vacant (by omega)] at had
      cases had
    valid := fun _ low => v.valid _ (by have := x.last;omega)
    ordered := fun _ _ lt low => v.ordered _ _ (by omega) (by have := x.last;omega)
    index := fun _ _ => rfl }

structure Bindings (s : Store) : Prop where
  order : s.projection=v.projection
  length : s.n=x.n
  key : ∀ i, i<x.n → s.key i=v.key (x.start+i)
  value : ∀ i, i<x.n → s.value i=v.value (x.start+i)

theorem exact_ : x.Bindings x.dense.toStore := ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end Slice
end ViveProofs.Libraries.BTree.Divide
