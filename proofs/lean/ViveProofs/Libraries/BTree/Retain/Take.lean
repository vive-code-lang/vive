-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.State
import ViveProofs.Libraries.BTree.Projection.Owned

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain.Take

open Traversal

def code : List Instr :=
  [.step (.unpack 0 [2,3]) 1 1,
   .step (.unpack 2 [4,5,6]) 2 2,
   .step (.unpack 4 [7,8,9,10]) 3 3,
   .step (.unpack 7 [11,12,13,14,15,16,17,18]) 4 4,
   .step (.store 13 (.reg 3) (.reg 18)) 5 12,
   .step (.stake 12 (.reg 3) 1) 6 12,
   .step (.bin .add 18 (.reg 3) (.lit 1)) 7 7,
   .step (.set 6 (.lit 1)) 8 8,
   .step (.pack 7 [11,12,13,14,15,16,17,18]) 9 9,
   .step (.pack 4 [7,8,9,10]) 10 10,
   .step (.pack 2 [4,5,6]) 11 11,
   .ret true,
   .step (.pack 7 [11,12,13,14,15,16,17,18]) 13 13,
   .step (.pack 4 [7,8,9,10]) 14 14,
   .step (.pack 2 [4,5,6]) 15 15,
   .step (.pack 0 [2,3]) 16 16,
   .ret false]

abbrev Layout (q : CheckedProc) := PLift (Body q code 16)
def inspect (q : CheckedProc) := body? q code 16

theorem worker {u : State} {v : Arena} (g : Layout q) (s : Tape) (live : i < v.n) (room : v.slot i < u.links.size)
    (hit : State.holds u v i) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (State.read u v s i),none,none]) m true
      #[none,some (v.pair i),some ((u.take v i).image v s)] m := by
  let w := u.take v i
  apply Produces.returns
  refine Produces.start g.down (n:=19) (s:=Bank.empty.set 0 (some (u.read v s i))) ?_
    (onlyInput (n:=3) (by decide) rfl 16)
  refine Records.unpack (g.down.site 0) (u.position v s i) rfl ?_
  refine Records.unpack (g.down.site 1) (u.parts v s) rfl ?_
  refine Records.unpack (g.down.site 2) (Mutable.Cursor.fields (u.map v) 0 s) rfl ?_
  refine Records.unpack (g.down.site 3) (u.fields v) rfl ?_
  refine Resident.Stable.Indices.store (j:=u.free.toNat) (g.down.site 4) u.links rfl rfl
    (by rw [show u.free.toNat.toUInt64 = u.free from UInt64.ofNat_toNat]; rfl) room (v.slot_fit live) ?_
  refine Sparse.takeItem (u:=u.toSparse) hit live (g.down.site 5) rfl rfl ?_
  refine At.bin (g.down.site 6) (inc (v.slot i)) rfl ?_
  refine At.write (g.down.site 7) 6 1 rfl ?_
  refine Records.pack (g.down.site 8) (w.fields v) rfl ?_
  refine Records.pack (g.down.site 9) (Mutable.Cursor.fields (w.map v) 0 s) rfl ?_
  refine Records.pack (g.down.site 10) (w.parts v s) rfl ?_
  exact At.finish (g.down.site 11) #[none,some (v.pair i),some (w.image v s)] rfl ⟨rfl,rfl,rfl⟩

namespace Set

def code (read : String) : List Instr :=
  [.step (.unpack 0 [3]) 1 1,.step (.call read [] [3,4,5] []) 2 5,
   .step (.unpack 4 [1,6]) 3 3,.step (.pack 2 [5]) 4 4,.ret true,
   .step (.pack 0 [3]) 6 6,.ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 4 Take.Layout
def inspect (p : Checked) (q : CheckedProc) := delegate p q 1 code 4 Take.inspect

theorem worker {u : State} {v : Arena} (g : Layout p q) (s : Tape) (live : i < v.n) (room : v.slot i < u.links.size)
    (hit : u.holds v i) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (Owned.wrap (u.read v s i)),none,none]) m true
      #[none,some (v.key i),some (Owned.wrap ((u.take v i).image v s))] m := by
  let item := u.read v s i
  let next_ := (u.take v i).image v s
  obtain ⟨_,ran⟩ := Take.worker (p:=p) (pol:=pol) (m:=m) g.inner s live room hit
  apply Produces.returns
  refine Produces.start g.body (n:=7) (s:=Bank.empty.set 0 (some (Owned.wrap item))) ?_ rfl
  refine Records.unpack (g.body.site 0) [item] rfl ?_
  refine At.call g.target (g.body.site 1) (fun s => ((s.set 3 none).set 4 (some (v.pair i))).set 5 (some next_))
    ran rfl (Resident.restore_three rfl) ?_
  refine Records.unpack (g.body.site 2) [v.key i,v.value i] rfl ?_
  refine Records.pack (g.body.site 3) [next_] rfl ?_
  exact At.finish (g.body.site 4) #[none,some (v.key i),some (Owned.wrap next_)] rfl ⟨rfl,rfl,rfl⟩

end Set

end Retain.Take

end ViveProofs.Libraries.BTree
