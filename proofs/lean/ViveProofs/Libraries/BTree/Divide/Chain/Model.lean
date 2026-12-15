-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Pieces
import ViveProofs.Libraries.BTree.Traversal.Advance.Worker

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort Traversal
open Resident.Stable (Indices)
variable {v : Arena}

namespace Slice

variable (x : Slice v)

def slot (i : Nat) := v.slot (x.start+i)
def prev (i : Nat) := if i=0 then 0 else x.slot (i-1)+1
theorem prev_next (i : Nat) : x.prev (i+1)=x.slot i+1 := by simp [prev]
theorem live (low : i<x.n) : x.start+i<v.n := by have := x.last;omega
theorem inside (low : i<x.n) : x.slot i<v.cells.size := v.inside (x.live low)
theorem unique (one : i<x.n) (two : j<x.n) (same : x.slot i=x.slot j) : i=j :=
  Nat.add_left_cancel (v.unique _ _ (x.live one) (x.live two) same)
theorem head (low : i≤x.n) : x.prev i<UInt64.size := by
  cases i with
  | zero => exact (by decide : 0<UInt64.size)
  | succ i => rw [x.prev_next];have := x.inside (i:=i) (by omega);have := v.width;omega

def Linked (links : Indices) (i : Nat) := ∀ j, j<i → links.map (x.slot j)=x.prev j

/-- The walk links only the input slots in the visited slice.
    All vacant slots keep their free-list pointers. -/
structure Edits (w z : Indices) (i : Nat) : Prop extends Indices.Same w z where
  chain : x.Linked z i
  outside : ∀ j, (∀ k, k<i → x.slot k≠j) → z.map j=w.map j

theorem Edits.start (x : Slice v) (w : Indices) : x.Edits w w 0 :=
  ⟨.refl _,fun _ h => by omega,fun _ _ => rfl⟩

theorem Edits.next {x : Slice v} (e : x.Edits w z i) (live : i<x.n) (room : v.cells.size≤w.size) :
    x.Edits w (z.write (x.slot i) (x.prev i)) (i+1) := by
  have low := x.inside live
  have := e.size
  refine ⟨e.toSame.trans ⟨rfl,Indices.size_write⟩,?_,?_⟩
  · intro j before
    by_cases here : j=i
    · subst j;exact z.at_write (by omega) (x.head (by omega))
    rw [z.kept (fun eq => here (x.unique (by omega) live eq.symm))]
    exact e.chain j (by omega)
  intro j other
  rw [z.kept (other i (by omega))]
  exact e.outside j (fun k before => other k (by omega))

end Slice

def region (v : Arena) (size : Nat) : Region := ⟨v,0,0,size⟩

end ViveProofs.Libraries.BTree.Divide
