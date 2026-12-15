-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Prepare.Sibling

namespace ViveProofs.Libraries.BTree.Pages.Prepare

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {w : Indices} {r : Row} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem seekRight (g : Layout p q) (b : Block w a (h+1) r) (unique : (r.part a).pages.Nodup)
    (width : w.size < UInt64.size) (fit : free < UInt64.size) (four : w.map (r.child i).addr=4) (low : i<r.count) :
    Runs p pol q m 21 (focus w a i free (r.child i).addr) (post w a h r i free m) := by
  obtain ⟨c,l,k,t,eq,pair⟩ := Neighbors.find b unique low
  have step := right (pol:=pol) (m:=m) g pair width fit four
  rw [←eq] at step
  exact step

private theorem chooseSibling (g : Layout p q) (b : Block w a (h+1) r) (unique : (r.part a).pages.Nodup)
    (width : w.size < UInt64.size) (fit : free < UInt64.size) (four : w.map (r.child i).addr=4)
    (low : i ≤ r.count) (live : 0 < r.count) :
    Runs p pol q m 7 (focus w a i free (r.child i).addr) (post w a h r i free m) := by
  have bound := b.hdr.count
  have size := w.sized a
  cases i with
  | zero =>
    intro s
    refine At.test (g.body.site 7) true rfl ?_
    exact seekRight g b unique width fit four live s
  | succ i =>
    obtain ⟨c,l,k,t,eq,pair⟩ := Neighbors.find b unique (show i<r.count by omega)
    have step := left (pol:=pol) (m:=m) g pair width fit four (by
      intro small
      change i+1 < w.map a at small
      rw [←eq]
      exact seekRight (i:=i+1) g b unique width fit four (by omega))
    rw [←eq] at step
    intro s
    exact Resident.testEq (g.body.site 7) (i:=i+1) (j:=0) rfl rfl (by omega) (by decide) (by omega) (fun _ => step s)

/-- Top-down deletion can continue in a child with at least
    five separators. Both endpoint ranks stay at their ends. -/
theorem worker (g : Layout p q) (b : Block w a (h+1) r) (unique : (r.part a).pages.Nodup)
    (width : w.size < UInt64.size) (fit : free < UInt64.size) (low : i ≤ r.count) (live : 0 < r.count) :
    Produces p pol (Machine.frame q (args w a i free)) m (post w a h r i free m) := by
  let base := bank w a i free Bank.empty
  have init : args w a i free ++ Array.replicate 12 none = packed 17 base := by
    refine Traversal.initialSlots (n:=5) _ base rfl ?_ 12
    intro j lo
    simp [base,bank,Bank.empty,Bank.set,show 0≠j by omega,show 1≠j by omega,show 2≠j by omega,show 3≠j by omega]
  have := b.hdr.size
  have := b.hdr.bound
  have selected := b.kids i low
  have := (selected.1.addr (by omega)).1.size
  have minimal := selected.2 (by omega)
  refine Produces.start g.body (n:=17) (s:=base) ?_ init
  refine At.bin (g.body.site 0) (add a 10) rfl ?_
  refine At.bin (g.body.site 1) (add (a+10) i) rfl ?_
  refine Indices.load (g.body.site 2) w (i:=a+10+i) rfl rfl (by omega) (by omega) ?_
  rw [b.read.child _ low (by omega)]
  refine Indices.load (g.body.site 3) w (i:=(r.child i).addr) rfl rfl (by omega) (by omega) ?_
  refine At.lt (g.body.site 4) (i:=4) (by decide) (w.sized (r.child i).addr) rfl rfl ?_ ?_
  · intro enough
    refine At.write (g.body.site 5) 4 (r.child i).addr.toUInt64 rfl ?_
    exact At.finish (g.body.site 6) (fields w a i free (r.child i).addr) rfl ⟨w,r,i,free,[],rfl,rfl,rfl,
      .unchanged b low enough⟩
  intro take
  exact At.rebase (chooseSibling g b unique width fit (by omega) low live) rfl

end ViveProofs.Libraries.BTree.Pages.Prepare
