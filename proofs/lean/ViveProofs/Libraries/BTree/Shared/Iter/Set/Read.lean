-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Set.Open
import ViveProofs.Libraries.BTree.Shared.Iter.Reader
import ViveProofs.Libraries.BTree.Shared.Set.Read

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Set

namespace Reader

abbrev Layout (p : Checked) (q : CheckedProc) (b : Bool) :=
  Delegate p q SetRead.code 3 (fun inner => Iter.Reader.Layout p inner b)

def inspect (p : Checked) (q : CheckedProc) (b : Bool) : Option (Layout p q b) :=
  delegate p q 2 SetRead.code 3 (fun inner => Iter.Reader.inspect p inner b)

theorem worker (g : Layout p q b) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (Set.args v x s none)) m (useful x)
      (Set.args v (x.next b) out (member v.toStore (x.pick b))) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  obtain ⟨_,out,run_,rest⟩ := Iter.Reader.worker (m:=m) (pol:=pol) g.inner ok
  have pick : (x.pick b).isSome = useful x := by by_cases h : x.live <;> simp [useful,Interval.pick,h]
  rw [←pick] at run_
  obtain ⟨_,ran⟩ := SetRead.lift v g.target g.body run_
  rw [pick] at ran
  exact ⟨_,out,ran,rest⟩

end Reader

end Set

end Iter

end Shared

end ViveProofs.Libraries.BTree
