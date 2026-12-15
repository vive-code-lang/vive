-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.State
import ViveProofs.Libraries.IndexedSort.Delegate
import ViveProofs.Libraries.BTree.Entry.Replace.Restore

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Put

def code (restore : String) : List Instr :=
  [.step (.unpack 0 [3, 4, 5, 6, 7]) 1 1,
   .step (.call restore [] [3, 6, 7, 1] []) 2 4,
   .step (.pack 2 [3, 4, 5]) 3 3,
   .ret true,
   .step (.pack 0 [3, 4, 5, 6, 7]) 5 5,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 5 (Replace.Restore.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 1 code 5 (Replace.Restore.inspect p)

theorem worker (g : Layout p q) (outside : Nat) (v : Arena) (live : i < v.n) (value : Value) (x : Interval) (s : Paths) :
    ∃ n, Returns p pol n (Machine.frame q (putArgs outside v x s i value)) m true (putOut outside (Replace.tree v i live value) x s) m := by
  let new := Replace.tree v i live value
  let u := (Bank.empty.set 0 (some (ticketOf outside v x s i))).set 1 (some value)
  obtain ⟨_,ran⟩ := Replace.Restore.worker (pol:=pol) (m:=m) g.inner v live value
  apply Produces.returns
  refine Produces.start g.body (n:=8) (s:=u) ?_ rfl
  refine Records.unpack (g.body.site 0) (ticketFields outside v x s i) rfl ?_
  refine At.call g.target (g.body.site 1) (fun a => ((a.set 3 (some new.object)).set 7 none).set 1 none) ran rfl
    (Resident.restore_three rfl) ?_
  refine Records.pack (g.body.site 2) (fields outside new.object new x s) rfl ?_
  exact At.finish (g.body.site 3) (putOut outside new x s) rfl ⟨rfl,rfl,rfl⟩

end Put

end Mutable

end ViveProofs.Libraries.BTree
