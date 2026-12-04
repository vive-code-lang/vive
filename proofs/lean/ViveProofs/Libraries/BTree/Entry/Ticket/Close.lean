-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Ticket.Recover
import ViveProofs.Libraries.BTree.Entry.Replace.Restore

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Ticket

namespace Occupied

def code (restore : String) : List Instr :=
  [.step (.unpack 0 [2, 3, 4]) 1 1,
   .step (.call restore [] [2, 3, 4, 1] []) 2 3,
   .ret true,
   .step (.pack 0 [2, 3, 4]) 4 4,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  restore : Target p
  body : Body q (code restore.name) 2
  restoreJob : Replace.Restore.Layout p restore.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let restore ← target p q 1
  let body ← body? q (code restore.name) 2
  return ⟨restore,body.down,
    ← Replace.Restore.inspect p restore.proc⟩

def args (v : Arena) (i : Nat) (val : Value) := #[some (occupied v i),some val,none]
def result (v : Arena) := #[none,none,some v.object]

theorem worker (g : Layout p q) (v : Arena) (h : i < v.n) (val : Value) :
    ∃ n, Returns p pol n (Machine.frame q (args v i val)) m true (result (Replace.tree v i h val)) m := by
  let dst := Replace.tree v i h val
  obtain ⟨_,ran⟩ := Replace.Restore.worker (pol:=pol) (m:=m) g.restoreJob v h val
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=5) (s:=(Bank.empty.set 0 (some (occupied v i))).set 1 (some val)) ?_ rfl
  refine Records.unpack (g.body.site 0) [Replace.pending v i,.word (v.slot i).toUInt64,v.key i] rfl ?_
  refine At.call g.restore (g.body.site 1) (fun z => ((z.set 2 (some dst.object)).set 4 none).set 1 none) ran rfl
    (by exact Nat.le_refl 4) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
  exact At.finish (g.body.site 2) (result dst) rfl ⟨rfl,rfl,rfl⟩

end Occupied

namespace Vacant

def code : List Instr :=
  [.step (.unpack 0 [1, 3, 4, 2]) 1 1,
   .ret true]

abbrev Layout (q : CheckedProc) := Body q code 2

def args (x : Needle v) (a i : Nat) := #[some (vacant x a i),none,none]
def result (x : Needle v) := #[none,some v.object,some x.needle]

theorem worker (g : Layout q) (x : Needle v) (a i : Nat) :
    ∃ n, Returns p pol n (Machine.frame q (args x a i)) m true (result x) m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g (n:=5) (s:=Bank.empty.set 0 (some (vacant x a i))) ?_ rfl
  refine Records.unpack (g.site 0) [v.object,.word a.toUInt64,.word i.toUInt64,x.needle] rfl ?_
  exact At.finish (g.site 1) (result x) rfl ⟨rfl,rfl,rfl⟩
end Vacant

end Ticket

end Entry

end ViveProofs.Libraries.BTree
