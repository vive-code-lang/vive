-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Map.Model

namespace ViveProofs.Libraries.BTree.Insert.Map

open Vive.Core Reference
variable {v u : Arena} {x : Entry.Needle v}

theorem Outcome.refusal (r : Outcome x val pol m op .denied u after) :
    x.rank=none ∧ v.n=v.cells.size ∧ Grow.Receipt v pol m false u after := by
  cases r with
  | denied no => cases no with | denied eq miss bad => exact ⟨miss,eq,bad⟩

theorem Outcome.resident (r : Outcome x val pol m op .duplicate u after) : ∃ i, x.rank=some i := by
  cases r with
  | keep yes | discard yes => obtain ⟨i,hit,_⟩ := yes.hit;exact ⟨i,hit⟩
  | replace _ hit _ => exact ⟨_,hit⟩

/-- Without an equivalent key the new pair lands at the cut.
    Read all prior keys and payloads at their shifted ranks. -/
theorem Outcome.bindings (r : Outcome x val pol m op .added u after) (old : Available v) :
    x.rank=none ∧ u.projection=v.projection ∧ u.n=v.n+1 ∧ u.pair x.place=.record [x.needle,val] ∧
      ∀ i, u.pair (Store.skip x.place i)=v.pair i ∧ u.slot (Store.skip x.place i)=v.slot i := by
  cases r with
  | added site ins =>
    have same := (site.ready old).1
    have store := congrArg Arena.toStore ins.change
    rw [store]
    refine ⟨site.leaf.1,same.projection,?_,?_,?_⟩
    · simp only [Leaf.updated,Leaf.store,same.count]
    · simp only [Store.pair,Leaf.updated,Leaf.store,Leaf.put]
    intro i
    simp only [Store.pair,Leaf.updated,Leaf.store,Leaf.other,same.key,same.value,same.slot,and_self]

end ViveProofs.Libraries.BTree.Insert.Map
