-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Kernel
import ViveProofs.Libraries.IndexedSort.Workers.Heap

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable.Fallback

def args (v : Region w) (data : Storage) : Slots := w.childArgs data ++ #[reg (v.pos 0),reg (v.pos v.n)]

theorem run {v : Region w} (g : Layout p q) (a : g.engine.Accepts w) (ready : v.ready data) :
    Produces p pol (Machine.frame g.heap.proc (args v data)) m
      ((v.mutable m).exit (args v) (HeapSort w.order v.n (v.read data))) := by
  let layout : Mutable.HeapLayout p w.receiver := ⟨g.engine.compareAt,g.engine.swapAt,g.sift,g.heap,g.sift_,g.heap_⟩
  exact Mutable.Fallback.run (v := v.mutable m) (data := data) layout (v.access a) ready

end Unstable.Fallback

end ViveProofs.Libraries.Resident
