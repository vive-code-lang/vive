-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Storage

namespace ViveProofs.Libraries.BinaryHeap

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
variable {xs : Storage}

theorem pop_read (live : i<xs.pop.size) : contents xs.pop i=contents xs i := by
  have lt : i<xs.size := by rw [Array.size_pop] at live;omega
  simp only [contents,Array.getElem?_eq_getElem live,Array.getElem?_eq_getElem lt,Option.getD_some,Array.getElem_pop]

theorem Ready.pop (s : Ready k xs) : Ready k xs.pop := by
  refine ⟨by rw [Array.size_pop];have := s.width;omega,fun i live => ?_⟩
  rw [pop_read live]
  exact s.keys _ (by rw [Array.size_pop] at live;omega)

theorem root_hole (old : Heap o xs_ 0 n) (low : m≤n) (same : ∀ i, 0<i → i<m → ys i=xs_ i) :
    Hole o ys m 0 := by
  refine ⟨?_,fun _ _ impossible _ _ => by have := impossible.higher;omega⟩
  intro p c par kid edge live
  have lt := edge.higher
  rw [same p (by omega) (by omega),same c (by omega) live]
  exact old p c (by omega) edge (by omega)

def last (xs : Storage) (on : 0<xs.size) := xs.swap 0 (xs.size-1)
def rest (xs : Storage) (on : 0<xs.size) := (last xs on).pop

theorem back (on : 0<xs.size) : (last xs on).back?=some (contents xs 0) := by
  have size : (last xs on).size=xs.size := by simp [last]
  unfold Array.back?
  rw [size,at_ (by omega : xs.size-1<(last xs on).size)]
  unfold last
  rw [Resident.Window.contents_swap,swap_right]

theorem remaining (on : 0<xs.size) : (rest xs on).size=xs.size-1 := by simp [rest,last]

theorem gap (g : Ordered k xs) (on : 0<xs.size) :
    Ready k (rest xs on) ∧ Hole k.order (contents (rest xs on)) (xs.size-1) 0 := by
  have low : xs.size-1<xs.size := by omega
  refine ⟨(g.toReady.swap on low).pop,root_hole g.tree (by omega) ?_⟩
  intro i positive live
  have room : i<(rest xs on).size := by rw [remaining];exact live
  unfold rest
  rw [pop_read room,last,Resident.Window.contents_swap on low,swap_away (by omega) (by omega)]

end ViveProofs.Libraries.BinaryHeap
