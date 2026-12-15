-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Split.Promote

namespace ViveProofs.Libraries.BTree.Pages.Split

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {w : Indices} {x : Site} {s : Supply} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

theorem worker (g : Layout p q) (h : Room w x) (pool : Pool w pages s) (pick : x.right=s.pick)
    (room : 20*(pages.length+2) ≤ w.size) :
    Produces p pol (Machine.frame q (args x w s)) m (post x w s m) := by
  let b := bank x w s Bank.empty
  have init : args x w s ++ Array.replicate 14 none = packed 20 b := by
    refine Traversal.initialSlots (n:=6) _ b rfl ?_ 14
    intro i low
    simp [b,bank,Bank.empty,Bank.set,show 0≠i by omega,show 1≠i by omega,
      show 2≠i by omega,show 3≠i by omega,show 4≠i by omega,show 5≠i by omega]
  obtain ⟨_,alloc⟩ := New.worker (p:=p) (m:=m) (pol:=pol) g.page pool room
  rw [←pick] at alloc
  let u := New.blank w x.right
  let y := s.next w
  let edit (s : Bank) := (((s.set 0 u.slot).set 1 (reg y.top)).set 2 (reg y.head)).set 6 (reg x.right)
  have fresh : Changed w u [x.right] := (New.reset h.right).1
  have keep := fresh.kept x.left h.left (by simp [h.lr])
  have := fresh.size
  have := h.width
  have := h.left.size
  have := h.right.size
  refine Produces.start g.body (n:=20) (s:=b) ?_ init
  refine At.write (g.body.site 0) 19 4 rfl ?_
  refine At.call g.acquire (g.body.site 1) edit alloc rfl (Traversal.restore_four rfl) ?_
  refine At.bin (g.body.site 2) (add x.left 5) rfl ?_
  refine At.bin (g.body.site 3) (add x.left 10) rfl ?_
  refine Indices.load (g.body.site 4) u (i:=x.left+10) rfl rfl (by omega) (by omega) ?_
  rw [keep _ (by omega) (by omega)]
  have can : Fits u (x.left+5) x.right 4 := ⟨by omega,by omega,by omega⟩
  obtain ⟨_,_,_,_,ran,v,rfl,rfl,rfl,cp⟩ := Slice.worker (m:=m) (pol:=pol) g.slice can (w.sized (x.left+10))
  refine At.call g.copy (g.body.site 5) (fun b => b.set 0 v.slot) ran rfl (restore_set rfl) ?_
  exact At.rebase (move (s:=s) g h cp) rfl

end ViveProofs.Libraries.BTree.Pages.Split
