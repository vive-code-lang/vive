-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.State
import ViveProofs.Libraries.BTree.Projection.Owned

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain.Keep

open Traversal

def code : List Instr :=
  [.step (.unpack 0 [1,2]) 1 1,
   .step (.unpack 1 [3,4,5]) 2 2,
   .step (.unpack 3 [6,7,8,9]) 3 3,
   .step (.unpack 6 [10,11,12,13,14,15,16,17]) 4 4,
   .step (.store 12 (.reg 2) (.reg 4)) 5 10,
   .step (.bin .add 4 (.reg 2) (.lit 1)) 6 6,
   .step (.pack 6 [10,11,12,13,14,15,16,17]) 7 7,
   .step (.pack 3 [6,7,8,9]) 8 8,
   .step (.pack 1 [3,4,5]) 9 9,
   .ret true,
   .step (.pack 6 [10,11,12,13,14,15,16,17]) 11 11,
   .step (.pack 3 [6,7,8,9]) 12 12,
   .step (.pack 1 [3,4,5]) 13 13,
   .step (.pack 0 [1,2]) 14 14,
   .ret false]

abbrev Layout (q : CheckedProc) := PLift (Body q code 16)
def inspect (q : CheckedProc) := body? q code 16

theorem worker {u : State} {v : Arena} (g : Layout q) (s : Tape) (live : i < v.n) (room : v.slot i < u.links.size) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (State.read u v s i),none]) m true
      #[none,some ((u.keep v i).image v s)] m := by
  let w := u.keep v i
  apply Produces.returns
  refine Produces.start g.down (n:=18) (s:=Bank.empty.set 0 (some (u.read v s i))) ?_
    (onlyInput (n:=2) (by decide) rfl 16)
  refine Records.unpack (g.down.site 0) (u.position v s i) rfl ?_
  refine Records.unpack (g.down.site 1) (u.parts v s) rfl ?_
  refine Records.unpack (g.down.site 2) (Mutable.Cursor.fields (u.map v) 0 s) rfl ?_
  refine Records.unpack (g.down.site 3) (u.fields v) rfl ?_
  refine Resident.Stable.Indices.store (j:=u.head.toNat) (g.down.site 4) u.links rfl rfl
    (by rw [show u.head.toNat.toUInt64 = u.head from UInt64.ofNat_toNat]; rfl) room (v.slot_fit live) ?_
  refine At.bin (g.down.site 5) (inc (v.slot i)) rfl ?_
  refine Records.pack (g.down.site 6) (w.fields v) rfl ?_
  refine Records.pack (g.down.site 7) (Mutable.Cursor.fields (w.map v) 0 s) rfl ?_
  refine Records.pack (g.down.site 8) (w.parts v s) rfl ?_
  exact At.finish (g.down.site 9) #[none,some (w.image v s)] rfl ⟨rfl,rfl,rfl⟩

namespace Set

abbrev Layout (p : Checked) (q : CheckedProc) := Owned.Layout p q Keep.Layout
def inspect (p : Checked) (q : CheckedProc) := Owned.inspect p q Keep.inspect

theorem worker {u : State} {v : Arena} (g : Layout p q) (s : Tape) (live : i < v.n) (room : v.slot i < u.links.size) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (Owned.wrap (u.read v s i)),none]) m true
      #[none,some (Owned.wrap ((u.keep v i).image v s))] m := by
  obtain ⟨_,ran⟩ := Keep.worker (p:=p) (pol:=pol) (m:=m) g.inner s live room
  exact Owned.lift g.target g.body (u.read v s i) (some ((u.keep v i).image v s)) ran

end Set

end Retain.Keep

end ViveProofs.Libraries.BTree
