-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Append.Choose

namespace ViveProofs.Libraries.BinaryHeap.Append

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem both (g : Layout p q k) (x y : HeapAt k) (a : x.xs.size≠0) (b : y.xs.size≠0) :
    Runs p pol q m (post x y pol m) 12 (inputs x y) := by
  intro s
  let bank := packed 15 (inputs x y s)
  have one : readArg bank (.reg 6)=.ok x.xs.size.toUInt64 := rfl
  have two : readArg bank (.reg 8)=.ok (x.xs.size+y.xs.size).toUInt64 := rfl
  refine At.branch (g.body.site 12) (total x y<UInt64.size) ?_ ?_ ?_
  · change runOp pol bank m (.cmp .le (.reg 6) (.reg 8))=_
    simp only [runOp,one,two,bind,pure,Except.bind,Except.pure,addition_fits x.ordered.width y.ordered.width]
    rfl
  · intro fit
    simp only [post,if_neg b,if_neg a,if_pos fit]
    exact choose g x y fit s
  intro huge
  simp only [post,if_neg b,if_neg a,if_neg huge]
  exact At.rebase (refuse g x y ⟨rfl,rfl,rfl⟩) rfl

theorem worker (g : Layout p q k) (x y : HeapAt k) :
    Produces p pol (Machine.frame q (pair x y)) m (post x y pol m) := by
  let bank := (Bank.empty.set 0 (some x.owner)).set 1 (some y.owner)
  refine Produces.start g.body (n:=15) (s:=bank) ?_ rfl
  refine Records.unpack (g.body.site 0) [x.buf] rfl ?_
  refine Records.unpack (g.body.site 1) [y.buf] rfl ?_
  refine At.write (g.body.site 2) 6 x.xs.size.toUInt64 rfl ?_
  refine At.write (g.body.site 3) 7 y.xs.size.toUInt64 rfl ?_
  refine At.set (g.body.site 4) x.xs.size.toUInt64 rfl ?_
  refine At.set (g.body.site 5) y.xs.size.toUInt64 rfl ?_
  refine Resident.testEq (g.body.site 6) (j:=0) rfl rfl y.ordered.width (by decide) ?_ ?_
  · intro empty
    simp only [post,if_pos empty]
    exact At.rebase (publish (g.body.site 7) (g.body.site 8) (g.body.site 9) x.buf y.buf ⟨rfl,rfl,rfl⟩) rfl
  intro src
  refine Resident.testEq (g.body.site 10) (j:=0) rfl rfl x.ordered.width (by decide) ?_ ?_
  · intro empty
    simp only [post,if_neg src,if_pos empty]
    exact At.rebase (switch g x.buf y.buf ⟨rfl,rfl,rfl⟩) rfl
  intro dst
  refine At.bin (g.body.site 11) (add x.xs.size y.xs.size) rfl ?_
  exact At.rebase (both g x y dst src) rfl

end ViveProofs.Libraries.BinaryHeap.Append
