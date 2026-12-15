-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.State

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Length

def code : List Instr :=
  [.step (.scalar 1 (.project 0 ⟨true,[2]⟩)) 1 1,
   .ret true]

abbrev Layout (_p : Checked) (q : CheckedProc) := PLift (Body q code 0)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := body? q code 0

theorem worker (g : Layout p q) (v : Arena) (x : Interval) (s : Paths) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref (iterator 0 v x s),none]) m true
      #[ref (iterator 0 v x s),reg x.length] m := by
  apply Produces.returns
  refine Produces.start g.down (n:=2) (s:=Bank.empty.set 0 (ref (iterator 0 v x s))) ?_ rfl
  refine At.write (g.down.site 0) 1 x.length.toUInt64 rfl ?_
  exact At.finish (g.down.site 1) #[ref (iterator 0 v x s),reg x.length] rfl ⟨rfl,rfl,rfl⟩

end Length

namespace Key

def code : List Instr :=
  [.step (.borrow 1 0 ⟨true,[4]⟩) 1 1,
   .ret true]

abbrev Layout (_p : Checked) (q : CheckedProc) := PLift (Body q code 0)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := body? q code 0

theorem worker (g : Layout p q) (outside : Nat) (v : Arena) (x : Interval) (s : Paths) (i : Nat) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref (ticketOf outside v x s i),none]) m true
      #[ref (ticketOf outside v x s i),ref (v.key i)] m := by
  apply Produces.returns
  refine Produces.start g.down (n:=2) (s:=Bank.empty.set 0 (ref (ticketOf outside v x s i))) ?_ rfl
  refine At.borrow (g.down.site 0) (v.key i) rfl ?_
  exact At.finish (g.down.site 1) #[ref (ticketOf outside v x s i),ref (v.key i)] rfl ⟨rfl,rfl,rfl⟩

end Key

namespace Close

def code : List Instr :=
  [.step (.unpack 0 [1, 2, 3]) 1 1,
   .step (.drop 2) 2 2,
   .ret true]

abbrev Layout (_p : Checked) (q : CheckedProc) := PLift (Body q code 2)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := body? q code 2

def after_ (v : Arena) (x : Interval) (s : Paths) (m : Memory) := release (image v x s) m

theorem worker (g : Layout p q) (outside : Nat) (v : Arena) (x : Interval) (s : Paths) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (iterator outside v x s),none]) m true
      #[none,some v.object] (after_ v x s m) := by
  let t := (Bank.empty.set 1 (some v.object)).set 3 (reg (x.length+outside))
  apply Produces.returns
  refine Produces.start g.down (n:=4) (s:=Bank.empty.set 0 (some (iterator outside v x s))) ?_ rfl
  refine Records.unpack (g.down.site 0) (fields outside v.object v x s) rfl ?_
  refine At.advance (g.down.site 1) (ok:=true) (t:=t) (after:=after_ v x s m) rfl ?_
  exact At.finish (g.down.site 2) #[none,some v.object] rfl ⟨rfl,rfl,rfl⟩

end Close

end Mutable

end ViveProofs.Libraries.BTree
