-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.State
import ViveProofs.Libraries.BTree.Entry.Replace.Restore

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Put

def code (restore : String) : List Instr :=
  [.step (.unpack 0 [2, 3, 4]) 1 1,
   .step (.unpack 2 [5, 6, 7]) 2 2,
   .step (.call restore [] [5, 3, 4, 1] []) 3 5,
   .step (.pack 2 [5, 6, 7]) 4 4,
   .ret true,
   .step (.pack 2 [5, 6, 7]) 6 6,
   .step (.pack 0 [2, 3, 4]) 7 7,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  restore : Target p
  body : Body q (code restore.name) 5
  restoreJob : Replace.Restore.Layout p restore.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let restore ← target p q 2
  let body ← body? q (code restore.name) 5
  return ⟨restore,body.down,
    ← Replace.Restore.inspect p restore.proc⟩

theorem worker (g : Layout p q) (v : Arena) (live : i < v.n) (value : Value) (x : Interval) (s : Paths) :
    ∃ n, Returns p pol n (Machine.frame q (putArgs v x s i value)) m true (putOut (Replace.tree v i live value) x s) m := by
  let new := Replace.tree v i live value
  let u := (Bank.empty.set 0 (some (ticketOf v x s i))).set 1 (some value)
  obtain ⟨_,ran⟩ := Replace.Restore.worker (pol:=pol) (m:=m) g.restoreJob v live value
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=8) (s:=u) ?_ rfl
  refine Records.unpack (g.body.site 0) [pending v x s i,.word (v.slot i).toUInt64,v.key i] rfl ?_
  refine Records.unpack (g.body.site 1) (fields (Replace.pending v i) v x s) rfl ?_
  refine At.call g.restore (g.body.site 2) (fun a => ((a.set 5 (some new.object)).set 4 none).set 1 none) ran rfl
    (by exact Nat.le_refl 4) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
  refine Records.pack (g.body.site 3) (fields new.object new x s) rfl ?_
  exact At.finish (g.body.site 4) (putOut new x s) rfl ⟨rfl,rfl,rfl⟩

end Put

end Mutable

end ViveProofs.Libraries.BTree
