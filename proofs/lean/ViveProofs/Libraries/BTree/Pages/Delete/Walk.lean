-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Internal
import ViveProofs.Libraries.BTree.Pages.Delete.Leaf

namespace ViveProofs.Libraries.BTree.Pages.Delete

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {x : Entry.Needle v} {w : Indices} {r : Row}
  {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem neighbors (g : Layout p q v.projection) (next : Loop p pol q m x root h)
    (b : Block w a (h+1) r) (nd : (r.part a).pages.Nodup) (width : w.size < UInt64.size)
    (fit : f < UInt64.size) (order : Binds v.toStore lo r.slots) (low : i<r.count)
    (yes : x.rank=some (lo+r.stop i)) :
    Runs p pol q m 22 (chosen x root w a f i (some (r.key i).toUInt64)) (post x root w (r.part a) (h+2) lo f m) := by
  let point := Site.at_ a r i
  obtain ⟨c,l,k,t,eq,s⟩ := Neighbors.find b nd low
  change Neighbors w point c h l k t at s
  change r=c.wrap (point.pair l k t) at eq
  have tree : point.tree c l k t=r.part a := by unfold Site.tree;rw [←eq];rfl
  have key : k=r.key i := by
    rw [←s.key,←b.read.key i low]
    change w.map (a+i+1)=w.map (a+1+i)
    rw [show a+i+1=a+1+i by omega]
  have step := internal g next s width fit (tree ▸ order) (eq ▸ yes)
  rw [tree,key] at step
  have := b.hdr.size
  have := b.hdr.bound
  intro frame
  refine At.bin (g.body.site 22) (add a 10) rfl ?_
  refine At.bin (g.body.site 23) (add (a+10) i) rfl ?_
  refine Indices.load (g.body.site 24) w (i:=a+10+i) rfl rfl (by omega) (by omega) ?_
  rw [b.read.child i (by omega) (by omega)]
  refine At.bin (g.body.site 25) (add (a+10+i) 1) rfl ?_
  refine Indices.load (g.body.site 26) w (i:=a+10+(i+1)) rfl rfl (by omega) (by omega) ?_
  rw [b.read.child (i+1) (by omega) (by omega)]
  exact At.rebase step rfl

theorem walk (g : Layout p q v.projection) (x : Entry.Needle v) (root h : Nat) : Loop p pol q m x root h := by
  induction h with
  | zero =>
    intro w r a f lo pos b _ width _ _ order window
    refine scan g width b order window ?_
    intro i hit c
    exact marker g width b (fun _ => inLeaf g width b c) (fun no => (no rfl).elim)
  | succ h ih =>
    intro w r a f lo pos b nd width fit nonzero order window
    refine scan g width b order window ?_
    intro i hit c
    refine marker g width b (by omega) ?_
    intro _
    cases c with
    | child low span => exact prepare g ih b nd width fit order low (nonzero (by omega)) span
    | found live hit => exact neighbors g ih b nd width fit order live hit

end ViveProofs.Libraries.BTree.Pages.Delete
