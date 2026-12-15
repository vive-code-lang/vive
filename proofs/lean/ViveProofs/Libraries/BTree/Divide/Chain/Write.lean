-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Chain.Code

namespace ViveProofs.Libraries.BTree.Divide.Chain

open Vive.Core Reference Library IndexedSort Traversal
open Resident.Stable (Indices)
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

theorem write (g : Layout p q) (x : Slice v) (ready : (region v size).Ready t (x.start+i))
    (room : v.cells.size≤w.size) (edits : x.Edits w z i) (low : i<x.n)
    (more : ∀ out u, (region v size).Ready out (x.start+(i+1)) → t.path.Same out.path → x.Edits w u (i+1) →
      Runs p pol q m P 10 (active x out u (i+1))) : Runs p pol q m P 4 (active x t z i) := by
  obtain ⟨_,out,ran,reach,change⟩ :=
    Advance.worker (m:=m) (pol:=pol) g.inner (region v size) t ready (x.live low)
  have pos : (region v size).Ready out (x.start+(i+1)) := by rw [←Nat.add_assoc];exact reach
  let j := x.slot i
  let next := z.write j (x.prev i)
  have inside : j<z.size := by rw [edits.size];exact Nat.lt_of_lt_of_le (x.inside low) room
  have step := more out next pos change.toSame (edits.next low room)
  intro s
  refine At.clear (g.body.site 4) 9 rfl ?_
  refine At.call g.target (g.body.site 5) (fun b => ((b.set 1 out.path.slot).set 2 (reg out.used)).set 9 (reg j))
    ran rfl (Resident.restore_three rfl) ?_
  refine At.set (g.body.site 6) j.toUInt64 rfl ?_
  refine Indices.store (i:=j) (j:=x.prev i) (g.body.site 7) z rfl rfl rfl inside (v.slot_fit (x.live low)) ?_
  refine At.bin (g.body.site 8) (add j 1) rfl ?_
  refine At.bin (g.body.site 9) (IndexedSort.subtract (show 1≤x.n-i by omega)) rfl ?_
  refine At.rebase step ?_
  unfold active
  rw [x.prev_next,Nat.sub_sub]
  rfl

end ViveProofs.Libraries.BTree.Divide.Chain
