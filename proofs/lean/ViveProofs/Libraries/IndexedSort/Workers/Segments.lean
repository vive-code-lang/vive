-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Workers.Insertion
import ViveProofs.Libraries.IndexedSort.Workers.Heap

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v) (part : Band v lo hi)

include a part in
theorem Kernel.heapRange (ready : v.ready m) :
    Produces p pol (Machine.frame g.h.heap.proc (v.swapArgs lo hi)) m
      (v.exit (v.swapArgs lo hi) (ResultRange v.order lo hi (v.read m))) := by
  have both : Fallback.args (part.focus m) = v.swapArgs lo hi := by
    rw [Fallback.args,part.swapArgs,Nat.zero_add,part.count]
  rw [←both]
  apply (Fallback.run g (part.access a) (part.first ready)).weaken
  rintro ok fields t ⟨same,valid,allow,heap⟩
  exact ⟨same,valid.1,allow,part.restore valid heap.moves,fun tag => part.ordered (HeapSort.sorted (tag ▸ heap))⟩

def inputs (v : View α) (lo hi : Nat) (probe : Bool) (signal : Option Value) : Slots :=
  #[v.slot,reg (v.pos lo),reg (v.pos hi),word (Repair.flag probe),signal]

theorem Band.input_eq {part : Band v lo hi} : Repair.args (part.focus m) probe signal = inputs v lo hi probe signal := by
  unfold Repair.args inputs
  rw [part.start,part.stop]
  rfl

structure Inserted (v : View α) (lo hi : Nat) (probe : Bool) (xs : Sequence α) (state : Exit) (ys : Sequence α) : Prop where
  edits : Edits lo hi xs ys
  sorted : state = .complete → OrderedRange v.order lo hi ys
  stopped : state = .stopped → probe = true
  small : hi ≤ lo+1 → state = .complete
  history : ∃ used, Pass v.order (hi-lo) probe 1 1 0 (shift xs lo) state (shift ys lo) used

include a part in
theorem Kernel.insertRange (ready : v.ready m) (safe : v.pos (lo+1) < UInt64.size) (probe : Bool) :
    ∃ fuel st t, Returns p pol fuel (Machine.frame g.h.insertion.proc (inputs v lo hi probe none)) m
      st.ok (inputs v lo hi probe st.signal) t ∧ v.ready t ∧ (st = .refused → v.mayRefuse) ∧
        Inserted v lo hi probe (v.read m) st (v.read t) := by
  have size : (part.focus m).pos 1 < UInt64.size := by rw [part.pos,Nat.add_comm 1 lo]; exact safe
  obtain ⟨fuel,_,_,t,run_,st,used,rfl,rfl,valid,allow,pass⟩ :=
    Repair.run (testing := probe) g (part.access a) size (part.first ready)
  refine ⟨fuel,st,t,?_,valid.1,fun h => allow (h ▸ rfl),part.restore valid pass.moves,?_,?_,?_,⟨used,pass⟩⟩
  · simpa only [Band.input_eq] using run_
  · intro tag
    exact part.ordered (pass.sorted Sorted.singleton.opened tag)
  · intro halt
    cases probe with
    | true => rfl
    | false => exact (pass.unlimited halt).elim
  · intro few
    apply pass.small
    change hi-lo ≤ 1
    omega

end ViveProofs.Libraries.IndexedSort
