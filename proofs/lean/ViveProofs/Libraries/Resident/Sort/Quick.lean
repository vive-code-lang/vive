-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Segments
import ViveProofs.Libraries.IndexedSort.Workers.Quick

namespace ViveProofs.Libraries.Resident
open Vive.Core Reference Library IndexedSort

namespace Unstable.Quick

abbrev Call := IndexedSort.Quick.Call

def args (v : Window) (call : Call) (data : Storage) : Slots :=
  v.childArgs data ++ #[reg call.lo,reg call.hi,reg call.depth]

def result (v : Window) (call : Call) (lo hi : Nat) (data : Storage) (m : Memory) :=
  post v m (args v call) lo hi data

theorem run {v : Window} (g : Layout p q) (a : g.engine.Accepts v) (limit : d < UInt64.size)
    (ready : v.Valid data) (band : Bounds v lo hi) (safe : lo+1 < UInt64.size) :
    let c : Call := ⟨lo,hi,d⟩
    Produces p pol (Machine.frame g.quick.proc (args v c data)) m (result v c lo hi data m) := by
  let layout : Mutable.QuickLayout p v.receiver :=
    ⟨g.engine.tuning,g.quick,g.heap,g.engine.partition,g.engine.insertion,g.quick_⟩
  have proof : Mutable.Quick.Delegates layout (v.mutable m) pol false := by
    constructor
    · intro xs lo hi part live
      apply (g.heapRange a ⟨part.order,part.limit⟩ live).weaken
      rintro ok out t ⟨ys,rfl,same,valid,allow,done⟩
      exact ⟨ys,rfl,same,valid,allow,done⟩
    · intro xs lo hi part inside live
      exact Insertion.pass g.engine a part.order part.limit inside live false
    · intro xs lo hi live high inside
      obtain ⟨fuel,_,_,_,ran,ys,b,rfl,rfl,rfl,valid,edits,split⟩ := Partition.run g.engine a live high inside
      refine ⟨fuel,ys,b,ran,valid,edits,?_⟩
      cases b <;> exact split
  apply (Mutable.Quick.run layout proof limit ready ⟨band.order,band.limit⟩ safe).weaken
  rintro ok out t ⟨ys,rfl,same,valid,allow,done⟩
  exact ⟨ys,rfl,same,valid,allow,done⟩

end Unstable.Quick
end ViveProofs.Libraries.Resident
