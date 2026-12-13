-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Heap

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

structure Bounds (w : Window) (lo hi : Nat) : Prop where
  order : lo ≤ hi
  limit : hi ≤ w.n

def segment (w : Window) (lo hi : Nat) (xs : Storage) := w.childArgs xs ++ #[reg lo,reg hi]

theorem Layout.heapRange (g : Layout p q) (accepts : g.engine.Accepts w) (part : Bounds w lo hi) (live : w.Valid xs) :
    Produces p pol (Machine.frame g.heap.proc (segment w lo hi xs)) m (post w m (segment w lo hi) lo hi xs) := by
  let v : Region w := ⟨xs,lo,hi-lo,by rw [Nat.sub_add_cancel part.order]; exact part.limit⟩
  have start : v.pos 0 = lo := Nat.zero_add _
  have stop : v.pos v.n = hi := Nat.sub_add_cancel part.order
  have args (xs) : Fallback.args v xs = segment w lo hi xs := by rw [Fallback.args,start,stop]; rfl
  rw [←args]
  apply (Fallback.run g accepts (v := v) ⟨live,.refl⟩).weaken
  rintro ok fields t ⟨ys,rfl,rfl,valid,allow,heap⟩
  have edits := v.edits valid heap.moves
  rw [stop] at edits
  refine ⟨ys,rfl,args ys,valid.1,allow,edits,?_⟩
  intro h
  have sorted : OrderedRange w.order lo (v.pos v.n) (w.read ys) :=
    OrderedRange.of_shift (HeapSort.sorted (h ▸ heap))
  rwa [stop] at sorted

end Unstable

end ViveProofs.Libraries.Resident
