-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Step.Path

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Step

variable {p : Checked} {pol : RunPolicy} {m : Memory} {q : CheckedProc} {v : Arena} {x : Interval} {s : Cursor}
  (g : Layout p q) (fit : Fits v z) (ok : Consuming v s x) (b : Bool)
include g fit ok

private theorem choose (live_ : x.live) (u : Bank) : PC p pol q m v x s b 10 (locals v x s b none (u.set 9 none)) := by
  refine At.write (g.body.site 10) 6 (s.side b).used.toUInt64 (by cases b <;> rfl) ?_
  refine At.write (g.body.site 11) 7 (zone v b).floor.toUInt64 (by cases b <;> rfl) ?_
  refine At.borrow (g.body.site 12) v.table rfl ?_
  exact At.rebase (path g ok b live_ fit) rfl

private theorem check_ (u : Bank) : PC p pol q m v x s b 1 (locals v x s b none (u.set 9 none)) := by
  refine Records.pack (g.body.site 1) (fields v s x) rfl ?_
  refine At.borrow (g.body.site 2) (value v s x) rfl ?_
  refine Records.unpack (g.body.site 3) (fields v s x) rfl ?_
  refine At.borrow (g.body.site 4) (.indexed x.length s.cells) rfl ?_
  refine At.write (g.body.site 5) 4 x.length.toUInt64 rfl ?_
  refine Resident.dropRef (g.body.site 6) (.indexed x.length s.cells) rfl ?_
  refine At.clear (g.body.site 23) 3 rfl ?_
  refine testZero (g.body.site 7) ok.items.fits rfl ?_ ?_
  · intro no
    have blank : ¬x.live := by unfold Interval.length at no; unfold Interval.live; omega
    exact At.rebase (spent_ g ok blank) rfl
  · intro h
    have live_ : x.live := by unfold Interval.length at h; unfold Interval.live; omega
    exact At.rebase (choose g fit ok b live_) rfl

theorem worker : ∃ cost out, Returns p pol cost (Machine.frame q (args v x s b none)) m (decide x.live)
    (args v (x.next b) out b (output v x b)) m ∧ Consuming v out (x.next b) ∧ Effect v x s b out := by
  let u := base v x s b none Bank.empty
  have hdr : args v x s b none ++ Array.replicate 14 none = packed 17 u := by
    apply initialSlots (n:=3) (args v x s b none) u rfl _ 14
    intro i n
    simp [u,base,Bank.set,Bank.put,Bank.empty,show 0≠i by omega,show 1≠i by omega]
  have proof : Produces p pol (Machine.frame q (args v x s b none)) m (answer v x s b m) := by
    refine Produces.start g.body (n:=17) (s:=u) ?_ hdr
    refine Records.unpack (g.body.site 0) (fields v s x) rfl ?_
    exact At.rebase (check_ g fit ok b) rfl
  obtain ⟨cost,_,_,_,ran,out,rfl,rfl,rfl,post⟩ := proof
  exact ⟨cost,out,ran,post⟩

end Step

end Into

end ViveProofs.Libraries.BTree
