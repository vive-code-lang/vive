-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Shrink.Model

namespace ViveProofs.Libraries.BTree.Pages.Shrink

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

private theorem run (g : Layout q) (b : Block w a h r) (nd : (r.part a).pages.Nodup)
    (width : w.size < UInt64.size) (fit : free < UInt64.size) :
    Produces p pol (Machine.frame q (args w a free)) m (post w (r.part a) h free m) := by
  let base := ((Bank.empty.set 0 w.slot).set 1 (reg a)).set 2 (reg free)
  have room := b.hdr.size
  refine Produces.start g.down (n:=6) (s:=base) ?_ rfl
  refine Indices.load (g.down.site 0) w (i:=a) rfl rfl (by omega) (by omega) ?_
  refine Resident.testEq (g.down.site 1) (j:=0) rfl rfl (w.sized _) (by decide) ?_ ?_
  · intro zero
    refine At.bin (g.down.site 2) (add a 10) rfl ?_
    refine Indices.load (g.down.site 3) w (i:=a+10) rfl rfl (by omega) (by omega) ?_
    refine Resident.testEq (g.down.site 4) (j:=0) rfl rfl (w.sized _) (by decide) ?_ ?_
    · intro end_
      have root : Root w (r.part a) h := ⟨b.live,fun on => (b.edge on end_).elim,nd⟩
      exact At.finish (g.down.site 8) (args w a free) rfl (stable root)
    intro alive
    cases h with
    | zero => exact (alive (b.hdr.marker rfl)).elim
    | succ h =>
      have none_ : r.count=0 := b.hdr.count.symm.trans zero
      let c := r.child 0
      have only : r=.one c := r.only none_
      have edge : w.map (a+10)=c.addr := b.read.child 0 (by omega) (by omega)
      have dropped : Reset w (w.write a free) (r.part a) c (h+1) h free a [a] := by
        rw [only] at b nd ⊢
        exact dropRoot b nd fit
      rw [edge]
      refine Indices.store (g.down.site 5) w (i:=a) (j:=free) rfl rfl rfl (by omega) (by omega) ?_
      refine At.write (g.down.site 6) 2 a.toUInt64 rfl ?_
      refine At.write (g.down.site 7) 1 c.addr.toUInt64 rfl ?_
      exact At.finish (g.down.site 8) (args (w.write a free) c.addr a) rfl ⟨_,c,_,a,[a],rfl,rfl,rfl,dropped⟩
  intro live
  have root : Root w (r.part a) h := ⟨b.live,fun _ => Nat.pos_of_ne_zero live,nd⟩
  exact At.finish (g.down.site 8) (args w a free) rfl (stable root)

theorem worker (g : Layout q) (x : Live w (h+1) t) (nd : t.pages.Nodup) (width : w.size < UInt64.size)
    (fit : free < UInt64.size) :
    Produces p pol (Machine.frame q (args w t.addr free)) m (post w t h free m) := by
  obtain ⟨r,eq,b⟩ := x.unpack
  have main := run (p:=p) (pol:=pol) (m:=m) g b (eq ▸ nd) width fit
  rwa [←eq] at main

end ViveProofs.Libraries.BTree.Pages.Shrink
