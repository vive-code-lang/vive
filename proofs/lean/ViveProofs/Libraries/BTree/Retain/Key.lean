-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Read

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

open Traversal

namespace Key

def code : List Instr :=
  [.step (.borrow 2 0 ⟨true,[1,0,0,0]⟩) 1 1,
   .step (.scalar 3 (.project 0 ⟨true,[1]⟩)) 2 2,
   .step (.borrowCell 4 2 (.reg 3)) 3 6,
   .step (.borrow 1 4 ⟨true,[0]⟩) 7 7,
   .ret true,.ret false,
   .step (.endLoans [2]) 5 5,
   .step (.endLoans [2,4]) 4 4]

abbrev Layout (q : CheckedProc) := PLift (Body q code 3)
def inspect (q : CheckedProc) := body? q code 3

private theorem borrow (site : q.code[pc]? = some (.step (.borrowCell dst src index) y z))
    (held : liveAt (packed n s) src = .ok (.reference (.indexed u.n u.cells)))
    (read : readArg (packed n s) index = .ok (v.slot i).toUInt64)
    (live : i < v.n) (hit : State.holds u v i)
    (more : At p pol q n y m (s.set dst (ref (v.pair i))) P) : At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ more
  unfold State.holds at hit
  simp [runOp,held,read,hit,UInt64.toNat_ofNat_of_lt' (v.slot_fit live),bind,pure,
    Except.bind,Except.pure,ref,packed_set,-Array.set!_eq_setIfInBounds]

theorem worker (g : Layout q) (t : Tape) (live : i < v.n) (hit : State.holds u v i) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref (u.read v t i),none]) m true
      #[ref (u.read v t i),ref (v.key i)] m := by
  apply Produces.returns
  refine Produces.start g.down (n:=5) (s:=Bank.empty.set 0 (ref (u.read v t i))) ?_ rfl
  refine At.borrow (g.down.site 0) (.indexed u.n u.cells) rfl ?_
  refine At.write (g.down.site 1) 3 (v.slot i).toUInt64 rfl ?_
  refine borrow (g.down.site 2) rfl rfl live hit ?_
  refine At.borrow (g.down.site 3) (v.key i) rfl ?_
  refine At.endLoans (g.down.site 7) rfl ?_
  exact At.finish (g.down.site 4) #[ref (u.read v t i),ref (v.key i)] rfl ⟨rfl,rfl,rfl⟩

namespace Set

def code (read : String) : List Instr :=
  [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1,.step (.call read [] [2,1] []) 4 5,
   .ret true,.ret false,.step (.endLoans [2]) 2 2,.step (.endLoans [2]) 3 3]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 1 Key.Layout
def inspect (p : Checked) (q : CheckedProc) := delegate p q 1 code 1 Key.inspect

theorem worker (g : Layout p q) (t : Tape) (live : i < v.n) (hit : State.holds u v i) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref (Owned.wrap (u.read v t i)),none]) m true
      #[ref (Owned.wrap (u.read v t i)),ref (v.key i)] m := by
  let item := u.read v t i
  obtain ⟨_,ran⟩ := Key.worker (p:=p) (pol:=pol) (m:=m) g.inner t live hit
  apply Produces.returns
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (ref (Owned.wrap item))) ?_ rfl
  refine At.borrow (g.body.site 0) item rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 1 (ref (v.key i))) ran rfl (restore_set rfl) ?_
  refine At.clear (g.body.site 4) 2 rfl ?_
  exact At.finish (g.body.site 2) #[ref (Owned.wrap item),ref (v.key i)] rfl ⟨rfl,rfl,rfl⟩

end Set

end Key

end Retain

end ViveProofs.Libraries.BTree
